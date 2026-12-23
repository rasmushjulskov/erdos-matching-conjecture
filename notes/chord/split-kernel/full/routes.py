"""Fixed work assignment for the 424-page job. Does not confer proof credit."""

import argparse
from collections import Counter
from pathlib import Path

from groups import assignments
from plan import PLAN, SIGN
from proof import digest, key, load, require, store, write_atomic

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


def expanded(plan):
    """The fourth Linux core is available. Move only unstarted homogeneous point pages."""
    value = partition(plan)
    pages = {p["tag"]: p for p in plan["pages"]}
    columns = []
    for role in ("one", "two"):
        ahead = value[role][15:]
        batch = [
            t for t in ahead if all(SIGN.fullmatch(m)[1] == "Word" for m in pages[t]["signs"])
        ][:60]
        require(len(batch) == 60, "wrong assignment size")
        value[role] = [t for t in value[role] if t not in batch]
        columns.append(batch)
    for a, b in zip(*columns, strict=True):
        value["linux"].extend([a, b])
    return value


BALANCED = "90bfaa5a88e2236f42dc628ad6d43d90edd0f6259afd68df2495dc476f665285"
REPORT = "c8f8747e64c2d371c835b4645b19c698da3ec278f3e6561fb044af252815d860"


def balanced(plan):
    """Use the same pinned order even on machines without a full input store."""
    path = Path(__file__).with_name("balanced.tsv")
    require(key(plan) == PLAN and digest(path) == REPORT, "changed balancing report")
    value = dict(plan=PLAN, **{w: [] for w in NAMES})
    for line in path.read_text().splitlines()[1:]:
        w, i, t, n, _, _ = line.split("\t")
        require(
            w in NAMES and int(i) == len(value[w]) + 1 and int(n) == assignments()[t][0],
            "invalid report row",
        )
        value[w].append(t)
    require(key(value) == BALANCED, "different balanced assignment")
    return value


THREE_SLOTS = "59cf6d06623bd2df8f3448326f426f36edd73d1d8b3f610d253c8ccafe7fb056"
POINT_TAIL = "2784e3ffcbbde745baa44583fd65eee8fb94fd08a7b2a2f4c71d7097b95d667b"


def three_slots(plan):
    """The third Mac slot opened early. Return twelve unprepared point pages."""
    routes = balanced(plan)
    pages = routes["linux"][107:119]
    require(pages == ["leaf-%04d" % n for n in range(2066, 2155, 8)], "wrong return window")
    del routes["linux"][107:119]
    for i, worker in enumerate(("one", "two")):
        routes[worker].extend(pages[i::2])
    require(key(routes) == THREE_SLOTS, "third-slot allocation mismatch")
    return routes


def point_tail(plan):
    """Keep the first 107 Linux addresses. Only move the unstarted suffix."""
    route = three_slots(plan)
    points = route["linux"][107:]
    del route["linux"][107:]
    require(len(points) == 30, "unexpected point suffix")
    for i, (role, begin, end) in enumerate((("original", 0, 3), ("one", 3, 10), ("two", 10, 21))):
        extra = points[begin:end] + points[21 + i :: 3]
        if role == "original":
            route[role][-2:-2] = extra
        else:
            route[role].extend(extra)
    require(key(route) == POINT_TAIL, "unexpected point allocation")
    return route


def validate(plan, value):
    require(
        key(plan) == PLAN
        and (
            value in (partition(plan), expanded(plan))
            or value == balanced(plan)
            or value == three_slots(plan)
            or value == point_tail(plan)
        ),
        "unknown or changed assignments",
    )
    seen = Counter(t for w in NAMES for t in value[w])
    require(seen == Counter(p["tag"] for p in plan["pages"]), "missing or overlapping page")
    require({"closing", "theorem"} <= set(value["original"]), "reserved final inputs")
    return value


def permitted(base, plan, only):
    path = base / "assignment.json"
    if not path.exists():
        require(
            not (base / "assign/original").exists() and base.parent.name != "workers",
            "missing assignment",
        )
        return set(only) or {p["tag"] for p in plan["pages"]}
    route = load(path)
    role = route["role"]
    require(role in NAMES, "no such worker")
    allowed = set(validate(plan, route["allocation"])[role])
    require(not only or set(only) <= allowed, "requested page belongs to another worker")
    return set(only) or allowed


def install(base, extend=False):
    plan = load(base / "input/plan.json.gz")
    initial = partition(plan)
    value = validate(plan, expanded(plan) if extend else initial)
    if extend:
        require((base / "assignment.json").is_file(), "install the initial schedule first")
        require((base / "proof" / REMOTE / "origin.json").is_file(), "import Linux pilot first")
        for role in ("one", "two"):
            moved = set(initial[role]) - set(value[role])
            worker = base / "workers" / role
            require(
                all(
                    not (worker / sub / tag).exists()
                    for tag in moved
                    for sub in ("proof", "active")
                ),
                "cannot move started work",
            )
        store(base / "assign" / "before-linux.json", initial)
    for role in NAMES:
        dest = base if role == "original" else base / "workers" / role
        record = dict(role=role, allocation=value)
        path = dest / "assignment.json"
        if path.exists():
            prior = load(path)
            if prior != record:
                require(
                    extend and prior == dict(role=role, allocation=initial),
                    "refusing to change an existing allocation",
                )
                store(path, record)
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
    parser.add_argument("--extend", action="store_true")
    args = parser.parse_args()
    install(args.base.resolve(), args.extend)
