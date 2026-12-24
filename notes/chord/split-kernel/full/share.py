"""Offline handoff. No network. An operator must pin the file and worker independently."""

import argparse
import fcntl
import json
from pathlib import Path
import re
import tempfile
import zipfile

from budget import Turn
from plan import PLAN
from compose import reconstruct
from peer import check_stamp, local_stamp, page_stamp
from proof import load, key, store, digest, require, write_atomic, canonical
from audit import sealed

COMMON = {"reference.json.gz", "group.json.gz", "input.json.gz", "current.json", "sealed.json"}
PART = re.compile(r"[0-9]{4,}[LR]*\.json\.gz")
MAX = 500_000_000


def roster(base, tags):
    plan = load(base / "input/plan.json.gz")
    require(key(plan) == PLAN, "foreign plan")
    table = {p["tag"]: p for p in plan["pages"] if p["kind"] != "final"}
    require(
        tags and len(set(tags)) == len(tags) and set(tags) <= table.keys(), "invalid page selection"
    )
    return {t: table[t] for t in tags}


def contents(folder):
    pieces = load(folder / "current.json")
    names = {p + ".json.gz" for p in pieces}
    require(all(PART.fullmatch(n) for n in names), "bad receipt name")
    optional = {"split.json"} if (folder / "split.json").exists() else set()
    return sorted(names | COMMON | optional)


def send(base, turn, file, tags):
    selected = roster(base, tags)
    require(
        not file.exists() and file.parent.resolve().is_relative_to(base), "use a fresh local path"
    )
    stamp = local_stamp(base / "input")
    seals = {}
    paths = {}
    size = 0
    for t, spec in selected.items():
        folder = base / "proof" / t
        require(
            not (folder / "origin.json").exists() and sealed(folder, spec, PLAN),
            "only locally checked sealed pages can be sent",
        )
        seals[t] = key(load(folder / "sealed.json"))
        for f in contents(folder):
            p = folder / f
            require(p.is_file() and not p.is_symlink(), "receipt type")
            paths[t + "/" + f] = p
            size += p.stat().st_size
    require(size < MAX - 1_000_000, "send fewer pages")
    turn.guard(full=True, reserve=size + 1_000_000)
    head = dict(plan=PLAN, pages=seals, stamp=stamp)
    scratch = file.with_suffix(".partial")
    with zipfile.ZipFile(scratch, "w") as bundle:
        bundle.writestr(zipfile.ZipInfo("manifest.json"), canonical(head))
        for name, path in sorted(paths.items()):
            turn.guard()
            bundle.writestr(zipfile.ZipInfo(name), path.read_bytes())
    scratch.replace(file)
    print("pages", len(seals), "sha256", digest(file), "platform", key(stamp), flush=True)


def materialize(base, staged, turn, file, pin, platform, tags):
    selected = roster(base, tags)
    require(digest(file) == pin, "receipt archive digest")
    with zipfile.ZipFile(file) as z:
        names = z.namelist()
        size = sum(e.file_size for e in z.infolist())
        require(
            size < MAX
            and len(names) == len(set(names))
            and all(e.compress_type == zipfile.ZIP_STORED for e in z.infolist()),
            "duplicate or large bundle",
        )
        turn.guard(full=True, reserve=size + 180_000_000)
        head = json.loads(z.read("manifest.json"))
        check_stamp(head["stamp"], platform)
        require(
            head.keys() == {"plan", "pages", "stamp"}
            and head["plan"] == PLAN
            and head["pages"].keys() == selected.keys(),
            "wrong transferred plan or tags",
        )
        grant = dict(head, pin=pin, platform=platform)
        store(staged / "peers" / (pin + ".json"), grant)
        expected = {"manifest.json"}
        for tag, spec in selected.items():
            dest = staged / "proof" / tag
            store(dest / "origin.json", dict(grant=key(grant), pin=pin))
            for f in ["current.json", "split.json"]:
                name = tag + "/" + f
                if name in names:
                    write_atomic(dest / f, z.read(name))
            for f in contents(dest):
                turn.guard()
                name = tag + "/" + f
                expected.add(name)
                write_atomic(dest / f, z.read(name))
            require(sealed(dest, spec, PLAN), "missing imported page " + tag)
            require(
                page_stamp(staged, dest, tag, None) == head["stamp"], "missing admissible worker"
            )
        require(set(names) == expected, "unexpected archive members")
    require(digest(file) == pin, "archive changed while importing")
    return grant


def receive(base, turn, file, pin, platform, tags):
    with tempfile.TemporaryDirectory(dir=base, prefix="transfer-") as name:
        staged = Path(name)
        (staged / "input").symlink_to(base / "input")
        grant = materialize(base, staged, turn, file, pin, platform, tags)
        same = []
        for tag in tags:
            prior = base / "proof" / tag
            if prior.exists():
                require(
                    (prior / "sealed.json").is_file()
                    and key(load(prior / "sealed.json")) == grant["pages"][tag]
                    and (prior / "origin.json").is_file()
                    and load(prior / "origin.json")["pin"] == pin,
                    "refusing to overwrite an existing page " + tag,
                )
                page_stamp(base, prior, tag, None)
                same.append(tag)
        # Reconstruct the permitted assumptions and check every byte of the receipts
        # before creating the first live page. Final coverage remains a separate check.
        with tempfile.TemporaryDirectory(dir=staged) as temp:
            reconstruct(staged, turn, Path(temp), partial=True, selected=tags)
        permit = base / "peers" / (pin + ".json")
        if permit.exists():
            require(load(permit) == grant, "receipt grant conflict")
        else:
            store(permit, grant)
        (base / "proof").mkdir(exist_ok=True)
        for tag in tags:
            if tag not in same:
                (staged / "proof" / tag).rename(base / "proof" / tag)
        print("imported", len(tags) - len(same), "unchanged", len(same), pin, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    cmd = parser.add_subparsers(dest="command", required=True)
    for act in ("send", "receive"):
        p = cmd.add_parser(act)
        p.add_argument("base", type=Path)
        p.add_argument("file", type=Path)
        p.add_argument("--only", nargs="+", required=True)
        if act == "receive":
            p.add_argument("--pin", required=True)
            p.add_argument("--platform", required=True)
    args = parser.parse_args()
    base = args.base.resolve()
    with (base / "driver.lock").open("a+") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        turn = Turn(base)
        if args.command == "send":
            send(base, turn, args.file.resolve(), args.only)
        else:
            receive(base, turn, args.file.resolve(), args.pin, args.platform, args.only)


if __name__ == "__main__":
    main()
