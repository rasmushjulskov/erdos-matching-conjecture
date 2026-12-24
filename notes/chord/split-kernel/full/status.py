"""Small read-only progress report. This does not certify anything."""

from collections import Counter
import argparse
from pathlib import Path
import json
import shutil

from proof import key, load, require, PINS
from plan import PLAN
from audit import breakdown


def status(base):
    plan = load(base / "input/plan.json.gz")
    require(key(plan) == PLAN, "foreign plan")
    sealed = Counter()
    pending = Counter()
    active = {}
    total = Counter()
    peak = 0
    ready = []
    for spec in plan["pages"]:
        tag = spec["tag"]
        group = spec["kind"]
        path = base / "proof" / tag
        if (path / "sealed.json").exists():
            summary = load(path / "sealed.json")
            require(summary["page"] == tag and summary["plan"] == PLAN, "wrong page")
            sealed[group] += 1
            ready.append(tag)
            total["later_signs"] += len(spec.get("slots", []))
            total["owners_sealed"] += summary["owners"]
        else:
            pending[group] += 1
            if not (path / "current.json").exists():
                continue
            groups = load(path / "group.json.gz")["groups"]
            split, ids, current = breakdown(path, groups)
            active[tag] = dict(done=len(current), pieces=len(ids), splits=len(split))
            summary = dict(
                owners=sum(len(ids[t]) for t in current),
                pieces=len(current),
                peak_mb=0,
                cpu_s=0,
                inputs=0,
            )
            for t in current:
                rec = load(path / (t + ".json.gz"))
                stats = rec["nanoda"]
                summary["peak_mb"] = max(summary["peak_mb"], stats["rss_mb"], stats["footprint_mb"])
                summary["cpu_s"] += stats["cpu"]
                summary["inputs"] += rec["bytes"]
        peak = max(peak, summary["peak_mb"])
        total.update({k: summary[k] for k in ("pieces", "owners", "cpu_s", "inputs")})
    total["cpu_s"] = round(total["cpu_s"], 3)
    scope = PINS["matching"]["kinds"]["thm"]
    return dict(
        plan=PLAN,
        pages=len(plan["pages"]),
        sealed=len(ready),
        by_kind=sealed,
        pending=pending,
        active=active,
        recorded=total,
        peak_mb=peak,
        expected=scope,
        remaining=scope - total["owners"],
        free=shutil.disk_usage(base).free,
        composed=(base / "composed.json").exists(),
        binding=(base / "binding/complete.json").exists(),
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path)
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    state = status(args.base.resolve())
    if args.json:
        print(json.dumps(state, indent=2))
        return
    n = state["recorded"]
    print(f"Sealed {state['sealed']}/{state['pages']} pages, {n['later_signs']}/2704 later signs.")
    print(
        f"Journal has {n['pieces']:,} receipts covering {n['owners']:,}/{state['expected']:,} planned theorems."
    )
    print(
        f"NanoDa {n['cpu_s']:,.1f} CPU s, max {state['peak_mb']:,.2f} MB, {state['free'] / 1e9:.2f} GB free."
    )
    for page, detail in state["active"].items():
        print(page, f"{detail['done']}/{detail['pieces']} pieces, {detail['splits']} splits.")
    print(
        "Clean binding recorded" if state["binding"] else "Clean binding pending",
        "and composition recorded." if state["composed"] else "and composition pending.",
    )
    print("This reports progress only. Use compose.py to validate the receipts.")


if __name__ == "__main__":
    main()
