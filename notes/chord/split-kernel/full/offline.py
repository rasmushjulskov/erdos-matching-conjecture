"""One leaf for a server without a Lean object store. All kernel checks run there."""

import argparse
import fcntl
import json
from pathlib import Path
import tempfile
import zipfile

from budget import Turn
from compose import used_modules
from kit import unpack
from peer import local_stamp
from plan import PLAN
from proof import canonical, digest, key, load, require, store, write_atomic
from run import Work
from share import roster, send
from routes import permitted

LIMIT = 350_000_000


def sources(base, tag, output, turn):
    spec = roster(base, [tag])[tag]
    plan = load(base / "input/plan.json.gz")
    require(spec["kind"] == "leaf", "only nonfinal leaves")
    require(tag not in permitted(base, plan, ()), "page must be delegated first")
    require(not (base / "proof" / tag).exists(), "already started locally")
    require(
        not output.exists() and output.parent.resolve().is_relative_to(base), "fresh local path"
    )
    with tempfile.TemporaryDirectory(dir=base, prefix="outgoing-") as name:
        session = Path(name)
        (session / "input").symlink_to(base / "input")
        work = Work(session, turn)
        info = work.generate(spec, work.temp)
        require(info["used"] == used_modules(spec, work.index), "changed page inputs")
        packet = output.with_suffix(".partial")
        turn.guard(full=True, reserve=info["bytes"] + 3_000_000)
        require(info["bytes"] < LIMIT, "oversize transport page")
        with zipfile.ZipFile(packet, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=1) as z:
            z.writestr("page.json", canonical(dict(plan=PLAN, tag=tag, source=info)))
            z.write(work.temp / "raw.ndjson", "raw.ndjson")
            # The receiver checks the exporter digest as data, and never executes it.
            for f in ("binary.json", "emit"):
                z.write(work.work / f, f)
        packet.replace(output)
        print(
            "input", digest(output), "bytes", output.stat().st_size, "raw", info["sha"], flush=True
        )
        store(output.with_suffix(".json"), dict(tag=tag, sha=digest(output), source=info))


class PreExported(Work):
    def generate(self, spec, temp):
        data = load(temp / "export.json")
        raw = temp / "raw.ndjson"
        require(
            data["plan"] == PLAN
            and data["spec"] == key(spec)
            and data["sha"] == digest(raw)
            and data["bytes"] == raw.stat().st_size
            and data["binary"] == self.binary["emit"]
            and data["used"] == used_modules(spec, self.index)
            and data["modules"] == key({m: self.index[m]["files"] for m in data["used"]}),
            "wrong staged export",
        )
        return data


def admit(base, args, turn):
    work = base / "input"
    work.mkdir(exist_ok=True)
    tag = args.only
    plan = unpack(args.kit, args.kit_pin, work)
    spec = roster(base, [tag])[tag]
    require(spec["kind"] == "leaf", "not a leaf")
    require(set(permitted(base, plan, [tag])) == {tag}, "not delegated")
    require(digest(args.file) == args.pin, "different transport bytes")
    turn.guard(full=True, reserve=LIMIT + 3_000_000)
    temp = base / "active" / tag
    temp.mkdir(parents=True, exist_ok=True)
    with zipfile.ZipFile(args.file) as z:
        require(
            sorted(z.namelist()) == ["binary.json", "emit", "page.json", "raw.ndjson"]
            and sum(m.file_size for m in z.infolist()) < LIMIT + 3_000_000,
            "wrong members",
        )
        header = json.loads(z.read("page.json"))
        require(header["plan"] == PLAN and header["tag"] == tag, "unrelated page")
        for f in ("binary.json", "emit"):
            write_atomic(work / f, z.read(f))
        (work / "emit").chmod(0o400)
        require(key(local_stamp(work)) == args.platform, "unapproved checker or exporter")
        store(temp / "export.json", header["source"])
        write_atomic(temp / "raw.ndjson", z.read("raw.ndjson"))
    require(digest(args.file) == args.pin, "transport bytes changed")
    result = base / (tag + ".zip")
    out = base / "proof" / tag
    if not (out / "sealed.json").exists():
        PreExported(base, turn).run([tag])
    require((out / "sealed.json").exists(), "another turn required")
    require(load(out / "input.json.gz")["sha"] == header["source"]["sha"], "stale page")
    send(base, turn, result, [tag])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="action", required=True)
    for act in ["make", "check"]:
        p = sub.add_parser(act)
        p.add_argument("base", type=Path)
        p.add_argument("file", type=Path)
        p.add_argument("--only", required=True)
        if act == "check":
            p.add_argument("--kit", required=True, type=Path)
            for arg in ["pin", "kit-pin", "platform"]:
                p.add_argument("--" + arg, required=True)
    args = parser.parse_args()
    base = args.base.resolve()
    base.mkdir(exist_ok=True, parents=True)
    with (base / "transport.lock").open("a+") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        turn = Turn(base)
        if args.action == "make":
            sources(base, args.only, args.file.resolve(), turn)
        else:
            admit(base, args, turn)


if __name__ == "__main__":
    main()
