"""Transfer only the untouched suffix of the Linux queue, between server pages.

The Linux service yields with stop-after-page. Leave that file in place
until the new assignment has been received and verified. The Mac can keep
checking its preceding pages throughout this handoff.
"""

import argparse
import fcntl
from pathlib import Path

from balance import allocation_report, types
from plan import PLAN
from proof import digest, key, load, require, store, write_atomic
from routes import NAMES, point_tail, three_slots, validate


def unstarted(root, tags, workers):
    for t in tags:
        paths = [root / "transfers" / (t + s) for s in (".in", ".json", ".zip", ".sent")]
        paths.append(root / "transfers/ready" / (t + ".json"))
        for w in workers:
            paths.extend((w / "proof" / t, w / "active" / t, w / (t + ".zip")))
            paths.extend([w / "ready" / (t + ".json"), w / "logs" / (t + ".log")])
        for path in paths:
            require(not (path.exists() or path.is_symlink()), "already started " + str(path))


def handoff(base, action, pin=None):
    remote = action in ("release", "remote-check")
    homes = {w: base / "workers" / w for w in NAMES}
    homes["original"] = base
    work = homes["linux"] if remote else base
    plan = load(work / "input/plan.json.gz")
    prior = validate(plan, three_slots(plan))
    after = validate(plan, point_tail(plan))
    tags = prior["linux"][107:]
    pages = {p["tag"]: p for p in plan["pages"]}
    require(after["linux"] == prior["linux"][:107], "different prefix")
    require(all(set(types(pages[t])) == {"Word"} for t in tags), "nonpoint in suffix")
    note = dict(plan=PLAN, previous=key(prior), next=key(after), released=tags)
    if action == "report":
        write_atomic(base / "point-tail.tsv", allocation_report(after))
        return
    owners = ["linux"] if remote else NAMES
    for w in owners:
        current = load(homes[w] / "assignment.json")
        require(current["role"] == w, "different role")
        require(
            current["allocation"] == prior
            or (action == "install" and current["allocation"] == after),
            "unexpected starting allocation",
        )
    unstarted(base, tags, [homes[w] for w in owners])
    receipt = base / "assign/point-tail.release"
    if action == "release":
        require((work / "stop-after-page").is_file(), "server has not yielded")
        store(receipt, note)
        print("release", digest(receipt))
    if action == "install":
        require(digest(receipt) == pin and load(receipt) == note, "missing or altered release")
        require(
            Path(__file__).with_name("point-tail.tsv").read_bytes() == allocation_report(after),
            "different point report",
        )
        store(base / "assign/before-tail.json", prior)
        # Revoke the suffix first. None of the Mac workers has to give up a page.
        for role in ("linux", "original", "one", "two"):
            store(homes[role] / "assignment.json", dict(role=role, allocation=after))
            write_atomic(base / "assign" / role, ("\n".join(after[role]) + "\n").encode())
    print(action, len(tags), "unstarted", key(after))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path)
    parser.add_argument(
        "action", choices=["remote-check", "mac-check", "release", "install", "report"]
    )
    parser.add_argument("--pin")
    args = parser.parse_args()
    base = args.base.resolve()
    if args.action in ("release", "install"):
        path = base / (
            "workers/linux/service.lock" if args.action == "release" else "dispatch.lock"
        )
        with path.open("a+") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            handoff(base, args.action, args.pin)
    else:
        handoff(base, args.action, args.pin)


if __name__ == "__main__":
    main()
