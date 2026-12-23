"""One bounded turn making inputs for the assigned Linux leaf pages."""

import argparse
import fcntl
from pathlib import Path
import time

from budget import Turn
from offline import sources
from proof import digest, load, require
from routes import REMOTE, validate
from groups import assignments
from balance import linux_safe


def prepare(base, count, turn):
    plan = load(base / "input/plan.json.gz")
    value = validate(plan, load(base / "assignment.json")["allocation"])
    require(
        load(base / "assignment.json") == dict(role="original", allocation=value),
        "assignment is not active",
    )
    require((base / "proof" / REMOTE / "origin.json").is_file(), "missing pilot")
    pages = {p["tag"]: p for p in plan["pages"]}
    folder = base / "transfers"
    n = 0
    for tag in value["linux"]:
        if n >= count or not turn.ready(40):
            break
        if tag == REMOTE or (base / "proof" / tag / "sealed.json").exists():
            continue
        spec = pages[tag]
        require(
            linux_safe(spec, assignments()[tag][0]),
            "page outside Linux budget",
        )
        file = folder / (tag + ".in")
        note = file.with_suffix(".json")
        if note.exists():
            if file.exists():
                require(digest(file) == load(note)["sha"], "changed outgoing bytes")
            continue
        if file.exists():
            # A stop between packet and descriptor publication. No worker could
            # have accepted this packet, which lacks the corresponding pin.
            file.unlink()
        sources(base, tag, file, turn)
        info = load(note)
        require(info["tag"] == tag and info["sha"] == digest(file), "outgoing input")
        n += 1
        print("prepared", tag, info["sha"], flush=True)
    print("prepared total", n, "elapsed", round(time.monotonic() - turn.start, 2), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path)
    parser.add_argument("--count", type=int, required=True)
    args = parser.parse_args()
    base = args.base.resolve()
    with (base / "dispatch.lock").open("a+") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        require(args.count > 0, "positive batch size")
        prepare(base, args.count, Turn(base, seconds=540))


if __name__ == "__main__":
    main()
