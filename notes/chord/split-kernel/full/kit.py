"""Portable, small job inputs. The kit contains no executable or project object.

The target must have the pinned Lean and Mathlib tools and the requested
subset of the old lib/ view (or the assembly object store). Verify the
transport digest independently before using the package.
"""

import argparse
from hashlib import sha256
from pathlib import Path
import zipfile

from budget import Turn
from plan import PLAN, LAST, OVERLAY, SEQUENCE, SCOPE
from proof import INDEX, PINS, key, load, write_atomic, tools, store, verify
from prepare import require, digest
from setup import link, native, control, CONTROL
from compose import used_modules

PINS_IN_KIT = {
    "index.json": INDEX,
    "order": SEQUENCE,
    "extra": OVERLAY,
    "scope": SCOPE,
    "standard.ndjson": verify.STANDARD,
    "instances.json": PINS["instances"],
    "extremes.cuts": CONTROL,
}
MEMBERS = set(PINS_IN_KIT) | {"plan.json.gz", "extremes.json"}


def check(directory):
    for name, pin in PINS_IN_KIT.items():
        require(digest(directory / name) == pin, "changed job input " + name)
    plan = load(directory / "plan.json.gz")
    require(key(plan) == PLAN, "queue pin")
    require(
        load(directory / "extremes.json")["sha256"] == PINS["extremes"], "changed writer control"
    )
    return plan


def archive(base, turn, pilot, output):
    require(
        not output.exists() and output.parent.resolve().is_relative_to(base),
        "keep the kit in this job's scratch directory",
    )
    record, cuts = control(pilot)
    work = base / "input"
    turn.guard(full=True, reserve=50_000_000)
    temp = output.with_suffix(".partial")
    with zipfile.ZipFile(temp, "w") as bundle:
        for name in sorted(MEMBERS):
            src = {"extremes.cuts": cuts, "extremes.json": record}.get(name, work / name)
            body = src.read_bytes()
            if name in PINS_IN_KIT:
                require(sha256(body).hexdigest() == PINS_IN_KIT[name], name)
            entry = zipfile.ZipInfo(name)
            bundle.writestr(entry, body, compress_type=zipfile.ZIP_DEFLATED, compresslevel=3)
    require(key(load(work / "plan.json.gz")) == PLAN, "nonmatching job")
    temp.replace(output)
    print("job kit", output.stat().st_size, "bytes", digest(output), flush=True)


def unpack(file, pin, work):
    require(digest(file) == pin, "wrong kit digest")
    with zipfile.ZipFile(file) as z:
        require(
            len(z.infolist()) == len(MEMBERS)
            and set(z.namelist()) == MEMBERS
            and sum(e.file_size for e in z.infolist()) < 40_000_000,
            "unexpected members",
        )
        for entry in z.infolist():
            dst = work / entry.filename
            body = z.read(entry)
            if dst.exists():
                require(digest(dst) == sha256(body).hexdigest(), "different job data")
            else:
                write_atomic(dst, body)
    require(digest(file) == pin, "kit changed during read")
    return check(work)


def wanted(work, plan, tags):
    index = load(work / "index.json")
    pages = {p["tag"]: p for p in plan["pages"] if p["kind"] != "final"}
    require(tags and set(tags) <= pages.keys(), "name nonfinal pages from this plan")
    using = set(used_modules(load(work / "extremes.json"), index))
    for t in tags:
        using.update(used_modules(pages[t], index))
    require(not using.intersection(LAST), "reserved final inputs")
    result = {}
    for m in sorted(using):
        entry = index[m]
        token = entry["token"]
        src = f"{entry['store']}/{token[:2]}/{token}/object"
        path = "/".join(m.split("."))
        for s, h in entry["files"].items():
            result[path + s] = [src + s, h]
    return result


def init(base, turn, args):
    require(not (base / "proof").exists(), "use a fresh directory")
    work = base / "input"
    work.mkdir(exist_ok=True, parents=True)
    turn.guard(full=True, reserve=55_000_000)
    plan = unpack(args.bundle, args.pin, work)
    needed = wanted(work, plan, args.only)
    request = dict(plan=PLAN, pages=args.only, files=needed)
    store(base / "objects.json.gz", request)
    print(
        len(needed), "object parts required, manifest", digest(base / "objects.json.gz"), flush=True
    )
    if args.lib is None and args.assembly is None:
        return
    for name, (storepath, h) in needed.items():
        path = args.lib / name if args.lib else args.assembly / storepath
        link(work / "lib" / name, path.resolve())
    require(digest(work / "index.json") == INDEX, "wrong old index")
    native(work, turn, work / "extremes.json", work / "extremes.cuts")
    binary = load(work / "binary.json")
    stamp = dict(kernel=tools(), emit=binary["emit"], control=binary["test"]["sha"])
    store(base / "worker.json", stamp)
    print("platform", key(stamp), stamp, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    cmd = parser.add_subparsers(dest="command", required=True)
    p = cmd.add_parser("make")
    p.add_argument("base", type=Path)
    p.add_argument("pilot", type=Path)
    p.add_argument("output", type=Path)
    p = cmd.add_parser("receive")
    p.add_argument("base", type=Path)
    p.add_argument("bundle", type=Path)
    p.add_argument("--pin", required=True)
    p.add_argument("--only", nargs="+", required=True)
    group = p.add_mutually_exclusive_group()
    group.add_argument("--lib", type=Path)
    group.add_argument("--assembly", type=Path)
    args = parser.parse_args()
    base = args.base.resolve()
    base.mkdir(exist_ok=True, parents=True)
    turn = Turn(base)
    if args.command == "make":
        archive(base, turn, args.pilot.resolve(), args.output.resolve())
    else:
        init(base, turn, args)


if __name__ == "__main__":
    main()
