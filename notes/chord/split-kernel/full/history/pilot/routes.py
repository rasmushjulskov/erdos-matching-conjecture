"""Fixed work assignment for the 424-page job. Does not confer proof credit."""

import argparse
from collections import Counter
from pathlib import Path

from groups import assignments
from plan import PLAN, SIGN
from proof import key, load, require, store, write_atomic

REMOTE = "leaf-1077"
NAMES = ("original", "one", "two", "linux")
# Keep the stress-test addresses, the first local receipt and mixed groups at home.
SPECIAL = {274, 653, 712, 908, 950, 1030, 1069, 1732, 2958, 4148}


def partition(plan):
    require(key(plan) == PLAN, "different plan")
    counts = assignments()
    table = {p["tag"]: p for p in plan["pages"]}
    by_type = {}
    home = []
    for tag, p in table.items():
        if tag == REMOTE:
            continue
        if p["kind"] != "leaf" or SPECIAL.intersection(p["slots"]):
            home.append(tag)
            continue
        kinds = {SIGN.fullmatch(x)[1] for x in p["signs"]}
        if len(kinds) != 1:
            home.append(tag)
            continue
        kind = kinds.pop()
        by_type.setdefault(kind, []).append(tag)
    # Reserve additional high-volume examples on the original worker.
    for kind, keep in [("Rect", 6), ("Strip", 5), ("Word", 9)]:
        tags = by_type[kind]
        tags.sort(key=lambda t: (counts[t][0], t))
        home.extend(tags[-keep:])
        del tags[-keep:]
    # Adjacent pages of the same kind and size go to opposite workers.
    jobs = [[], []]
    for kind in sorted(by_type):
        starting = int(len(jobs[0]) > len(jobs[1]))
        for i, t in enumerate(by_type[kind]):
            jobs[starting ^ (i % 2)].append(t)

    # Interleave the three types so early rates also measure large leaves.
    def spread(tags):
        blocks = {}
        for tag in tags:
            k = SIGN.fullmatch(table[tag]["signs"][0])[1]
            blocks.setdefault(k, []).append(tag)
        ranked = []
        for vals in blocks.values():
            # Alternate high and low costs, starting at the low end.
            seq = [vals[i // 2] if i % 2 == 0 else vals[-1 - i // 2] for i in range(len(vals))]
            ranked += [(i / len(seq), -len(seq), t) for i, t in enumerate(seq)]
        return [t for _, _, t in sorted(ranked)]

    return dict(
        plan=PLAN, original=sorted(home), one=spread(jobs[0]), two=spread(jobs[1]), linux=[REMOTE]
    )


def validate(plan, value):
    require(key(plan) == PLAN and value == partition(plan), "unknown or changed assignments")
    seen = Counter(t for w in NAMES for t in value[w])
    require(seen == Counter(p["tag"] for p in plan["pages"]), "missing or overlapping page")
    require({"closing", "theorem"} <= set(value["original"]), "reserved final inputs")
    return value


def permitted(base, plan, only):
    path = base / "assignment.json"
    if not path.exists():
        return set(only) or {p["tag"] for p in plan["pages"]}
    route = load(path)
    role = route["role"]
    require(role in NAMES, "no such worker")
    allowed = set(validate(plan, route["allocation"])[role])
    require(not only or set(only) <= allowed, "requested page belongs to another worker")
    return set(only) or allowed


def install(base):
    plan = load(base / "input/plan.json.gz")
    value = validate(plan, partition(plan))
    for role in NAMES:
        dest = base if role == "original" else base / "workers" / role
        record = dict(role=role, allocation=value)
        path = dest / "assignment.json"
        if path.exists():
            require(load(path) == record, "refusing to change an existing allocation")
        else:
            if role == "original":
                started = {p.name for p in (dest / "proof").iterdir() if p.is_dir()}
                require(started <= set(value[role]), "a page is already in progress")
            store(path, record)
        tags = value[role]
        write_atomic(base / "assign" / role, ("\n".join(tags) + "\n").encode())
        print(role, len(tags), sum(assignments()[t][0] for t in tags), key(tags), "first", tags[:5])
    print("assignment", key(value))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path)
    install(parser.parse_args().base.resolve())
