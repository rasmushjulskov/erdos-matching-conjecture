"""List scheduling of a fixed snapshot. Costs affect ordering, never proof credit."""

import argparse
from collections import Counter
from pathlib import Path

from groups import assignments
from plan import PLAN, SIGN, ordered
from proof import key, load, require, store, write_atomic
from routes import NAMES, expanded, balanced, validate, three_slots

MAC = NAMES[:3]
END = ["closing", "theorem"]
LINUX_PREFIX = 23  # one pilot and the first two prepared batches
ORIGINAL = ["core-%03d" % i for i in [0, 1, 2, 3, 4, 5, 7, 10]]
ORIGINAL += ["library-%03d" % i for i in range(5)] + ["poly", "leaf-1069"]


def types(p):
    return Counter(SIGN.fullmatch(m)[1] for m in p["signs"])


def linux_safe(p, n):
    if p["kind"] != "leaf":
        return False
    kinds = types(p)
    # Homogeneous pages with measured small exports. The older schedules and
    # layouts include peaks of 4.5 to 9.3 GB and are kept on the Mac.
    return len(kinds) == 1 and (
        "Word" in kinds or ("Strip" in kinds and n <= 1800) or ("Rect" in kinds and n <= 2900)
    )


def price(p, rows, n):
    """Estimate occupied seconds. Linux pays kernel time, Mac pays its writer costs."""
    kind = p["kind"]
    if kind == "leaf":
        ks = types(p)
        if len(ks) > 1:
            mac = 30 + sum(ks[k] * t for k, t in [("Word", 14), ("Strip", 22), ("Rect", 49)])
        elif "Word" in ks:
            mac = 61 if n < 3000 else 155
        elif "Strip" in ks:
            mac = 36 + n * 0.058
        else:
            mac = 39 + n * 0.042
        if not linux_safe(p, n):
            return round(mac), None, 0
        if "Word" in ks:
            return mac, (72 if n < 3000 else 187), 13
        return round(mac), round((mac - 20) * 1.70), 22
    if kind == "legacy":
        # Interpolate between count and volume relative to the 1,799-name pilot.
        return round(28 + 1.17 * 217.92 * (len(p["tokens"]) + n / 1799) / 2), None, 0
    if kind in {"core", "application"}:
        cpu = 0
        for i in p["ids"]:
            m = rows[i][0].split(".")[-1]
            if m.startswith("Stamp") and "Proof" in m:
                cpu += 1.85
            elif "SavedLink" in m:
                cpu += 0.24
            elif m.startswith(("Stamp", "SignWitnessTable")):
                cpu += 0.4
            else:
                cpu += 0.095
        return round(28 + 1.17 * cpu), None, 0
    return (60 if kind == "joins" else 45), None, 0


def schedule(plan, rows):
    old = expanded(plan)
    pages = {p["tag"]: p for p in plan["pages"]}
    weights = {t: price(p, rows, assignments()[t][0]) for t, p in pages.items()}
    # These lists bound the in-flight turns. No live job is revoked.
    fixed = dict(
        original=ORIGINAL + ["core-006"],
        one=old["one"][:20],
        two=old["two"][:20],
        linux=old["linux"][:LINUX_PREFIX],
    )
    done = set(ORIGINAL + old["one"][:8] + old["two"][:5] + old["linux"][:11])
    # About 90 minutes with two of the three slots available. The final
    # composition is serial and charged separately from the balancing objective.
    load_s = {w: (1800 if w in MAC else 0) for w in NAMES}
    cost = {}
    packs = {w: list(ts) for w, ts in fixed.items()}
    left = set(pages) - set(END)
    for w in NAMES:
        for t in fixed[w]:
            mac, linux, _ = weights[t]
            seconds = linux if w == "linux" else mac
            cost[t] = 0 if t in done else 150 if t == "core-006" else seconds
            load_s[w] += cost[t]
            left.remove(t)

    def ispoint(t):
        p = pages[t]
        return p["kind"] == "leaf" and set(types(p)) == {"Word"}

    # Fill the Linux head start with the largest eligible non-point jobs first.
    # Work in descending Mac duration, with ordinary packed points as fillers.
    for t in sorted(left, key=lambda t: (ispoint(t), -weights[t][0], t)):
        mac, linux, writer = weights[t]
        w = min(MAC, key=lambda role: (load_s[role], role))
        if linux is not None and load_s["linux"] + linux < load_s[w] + mac:
            w = "linux"
            for role in MAC:
                load_s[role] += writer / 3
        cost[t] = linux if w == "linux" else mac
        packs[w].append(t)
        load_s[w] += cost[t]

    def order(t):
        return (ispoint(t), -cost[t], t)

    for w in MAC:
        past = [t for t in packs[w] if not cost[t]]
        under_way = {"original": ["core-006"], "one": old["one"][8:9], "two": old["two"][5:7]}[w]
        packs[w] = past + under_way + sorted(set(packs[w]) - set(past + under_way), key=order)
    packs["linux"] = fixed["linux"] + sorted(packs["linux"][LINUX_PREFIX:], key=order)
    packs["original"] += END
    cost.update({t: weights[t][0] for t in END})
    value = dict(plan=PLAN, **packs)
    require(
        Counter(t for w in NAMES for t in value[w]) == Counter(pages.keys()), "coverage failure"
    )
    require(
        all(linux_safe(pages[t], assignments()[t][0]) for t in packs["linux"]),
        "unsupported Linux page",
    )
    return value, cost, load_s


def report(base, target):
    plan = load(base / "input/plan.json.gz")
    value, cost, load_s = schedule(plan, ordered(base / "input")[0])
    old = expanded(plan)
    prior = {t: w for w in NAMES for t in old[w]}
    lines = ["worker\tordinal\tpage\ttheorems\tprior_worker\testimated_seconds"]
    for w in NAMES:
        print(
            w,
            len(value[w]),
            round(load_s[w] / 3600, 3),
            "h",
            Counter(t.split("-")[0] for t in value[w]),
            "from",
            Counter(prior[t] for t in value[w]),
        )
        print("first", [(t, cost[t]) for t in value[w] if cost[t]][:7])
        for i, t in enumerate(value[w], 1):
            lines.append(f"{w}\t{i}\t{t}\t{assignments()[t][0]}\t{prior[t]}\t{cost[t]}")
    data = ("\n".join(lines) + "\n").encode()
    if target.exists():
        require(target.read_bytes() == data, "wrong balancing ledger")
    else:
        write_atomic(target, data)
    print("balance", key(value))

    return value


def allocation_report(value):
    rows = ["worker\tordinal\tpage\ttheorems"]
    for w in NAMES:
        rows.extend(f"{w}\t{i}\t{t}\t{assignments()[t][0]}" for i, t in enumerate(value[w], 1))
    return ("\n".join(rows) + "\n").encode()


def install(base, value, third=False):
    """Only hand off unstarted pages. Call at the reserved prefix of each queue."""
    plan = load(base / "input/plan.json.gz")
    old = balanced(plan) if third else expanded(plan)
    require(value == (three_slots(plan) if third else balanced(plan)), "different schedule")
    validate(plan, value)
    roots = {w: base if w == "original" else base / "workers" / w for w in NAMES}
    for w, root in roots.items():
        prior = load(root / "assignment.json")
        require(
            prior["role"] == w and prior["allocation"] in (old, value), "wrong starting allocation"
        )
        for t in set(old[w]) - set(value[w]):
            for dest in roots.values():
                require(
                    not any((dest / sub / t).exists() for sub in ("proof", "active")),
                    "already started " + t,
                )
            require(
                not any((base / "transfers" / (t + ext)).exists() for ext in (".json", ".in")),
                "already dispatched " + t,
            )
    store(base / "assign" / ("before-third.json" if third else "before-balance.json"), old)
    for w, root in roots.items():
        store(root / "assignment.json", dict(role=w, allocation=value))
        write_atomic(base / "assign" / w, ("\n".join(value[w]) + "\n").encode())
    print("installed", key(value))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--install", action="store_true")
    parser.add_argument("--third-slot", action="store_true")
    args = parser.parse_args()
    base = args.base.resolve()
    if args.third_slot:
        value = three_slots(load(base / "input/plan.json.gz"))
        data = allocation_report(value)
        if args.output.exists():
            require(args.output.read_bytes() == data, "wrong assignment report")
        else:
            write_atomic(args.output, data)
        for w in NAMES:
            print(w, len(value[w]), sum(assignments()[t][0] for t in value[w]))
        print("three slots", key(value))
    else:
        value = report(base, args.output)
    if args.install:
        install(base, value, args.third_slot)


if __name__ == "__main__":
    main()
