"""Read-only counts. Each seal contributes at most once, even after handoff."""

import argparse
from collections import Counter
import json
from pathlib import Path
import shutil

from groups import assignments
from plan import PLAN
from proof import key, load, require
from routes import NAMES, validate


def summary(base):
    plan = load(base / "input/plan.json.gz")
    route = validate(plan, load(base / "assignment.json")["allocation"])
    specs = {p["tag"]: p for p in plan["pages"]}
    weights = assignments()
    counts = {}
    seen = {}
    for who in NAMES:
        worker = base if who == "original" else base / "workers" / who
        totals = Counter(pages=len(route[who]))
        for tag in route[who]:
            local = base / "proof" / tag / "sealed.json"
            own = worker / "proof" / tag / "sealed.json"
            home = local.is_file()
            if home:
                totals["admitted"] += 1
            if not home and not own.is_file():
                continue
            seal = load(local if home else own)
            if home and local != own and own.exists():
                require(key(load(own)) == key(seal), "different seals for " + tag)
            require(
                seal["page"] == tag
                and seal["plan"] == PLAN
                and tag not in seen
                and seal["owners"] == weights[tag][0],
                "incorrect page or count",
            )
            seen[tag] = key(seal)
            totals.update(
                complete=1,
                owners=seal["owners"],
                pieces=seal["pieces"],
                signs=len(specs[tag].get("slots", [])),
                cpu=seal["cpu_s"],
            )
            totals["peak"] = max(totals["peak"], seal["peak_mb"])
        counts[who] = totals
    counts["total"] = sum(counts.values(), Counter())
    counts["total"]["peak"] = max(counts[k]["peak"] for k in NAMES)
    return dict(
        plan=PLAN,
        allocation=key(route),
        seals=key(seen),
        free=shutil.disk_usage(base).free,
        workers=counts,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path)
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    state = summary(args.base.resolve())
    if args.json:
        print(json.dumps(state, indent=2))
        return
    print("worker   sealed  at home  theorems  signs  pieces    CPU s    max MB")
    for role, t in state["workers"].items():
        print(
            f"{role:<8} {t['complete']:>3}/{t['pages']:<3} {t['admitted']:>6} {t['owners']:>9,} {t['signs']:>6} "
            f"{t['pieces']:>6} {t['cpu']:>9.1f} {t['peak']:>9.2f}"
        )
    print(f"{state['free'] / 1e9:.2f} GB free. Progress only. Linux counts require import.")


if __name__ == "__main__":
    main()
