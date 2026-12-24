"""Install only pages delegated away from the original queue, without stopping it."""

import argparse
import fcntl
import gzip
import json
from pathlib import Path
import tempfile
import zipfile

from budget import Turn
from peer import HEX, local_stamp
from proof import digest, key, load, require, store
from routes import permitted, validate
from share import receive, send


def check_export(path, pin, tag, source):
    require(digest(path) == pin, "unapproved receipt bytes")
    require(source["tag"] == tag, "different source page")
    with zipfile.ZipFile(path) as z:
        info = z.getinfo(tag + "/input.json.gz")
        require(
            info.file_size < 5_000_000 and info.compress_type == zipfile.ZIP_STORED,
            "unexpected source data",
        )
        data = json.loads(gzip.decompress(z.read(info)))
        del data["scan"]
        require(data == source["source"], "different Mac export")


def collect(base, turn, role, tags, pins=(), platform=None):
    plan = load(base / "input/plan.json.gz")
    route = load(base / "assignment.json")
    require(route["role"] == "original", "wrong destination")
    allocation = validate(plan, route["allocation"])
    require(
        role in ("one", "two", "linux") and tags and len(set(tags)) == len(tags),
        "unknown worker or repeated receipt",
    )
    require(
        set(tags) <= set(allocation[role]) and not set(tags) & permitted(base, plan, ()),
        "outside assigned pages",
    )
    if role == "linux":
        require(len(tags) == len(pins) and platform, "separate archive and platform pins needed")
        require(HEX.fullmatch(platform), "bad platform pin")
        approval = base / "assign/linux-platform.json"
        if approval.exists():
            require(load(approval)["platform"] == platform, "changed Linux approval")
        else:
            store(approval, dict(platform=platform))
        for t, pin in zip(tags, pins, strict=True):
            path = base / "transfers" / (t + ".zip")
            check_export(path, pin, t, load(path.with_suffix(".json")))
            receive(base, turn, path, pin, platform, [t])
    else:
        worker = base / "workers" / role
        approved = local_stamp(base / "input")
        require(local_stamp(worker / "input") == approved, "foreign local platform")
        require(set(tags) <= permitted(worker, plan, ()), "worker routing mismatch")
        with tempfile.TemporaryDirectory(dir=worker, prefix="outbox-") as name:
            path = Path(name) / "handoff.zip"
            send(worker, turn, path, tags)
            receive(base, turn, path, digest(path), key(approved), tags)
    record = {t: key(load(base / "proof" / t / "sealed.json")) for t in tags}
    store(base / "imports" / (key(record) + ".json"), dict(role=role, seals=record))
    print("verified return", role, len(tags), key(record), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path)
    parser.add_argument("role", choices=["one", "two", "linux"])
    parser.add_argument("--only", nargs="+", required=True)
    parser.add_argument("--pin", nargs="+", default=[])
    parser.add_argument("--platform")
    args = parser.parse_args()
    base = args.base.resolve()
    # The original writer's fixed allocation excludes these folders. Receivers
    # serialize with one another and publish by rename only after reconstruction.
    with (base / "return.lock").open("a+") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        collect(base, Turn(base), args.role, args.only, args.pin, args.platform)


if __name__ == "__main__":
    main()
