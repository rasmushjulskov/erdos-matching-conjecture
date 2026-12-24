"""Did the closing check use the same 422 pages as the December 23 queue?

This is a provenance check for one run only. A fresh replay has fresh
timings and new receipt hashes. Use compose.py and linear.py for validity.
"""

import argparse
from pathlib import Path

from init_coverage import PLAN, key, read, require


BEFORE = "f7e59f5324022ee18f72826f7b7ddc0e78dea5d0edfcd524185f47210feda3e3"
REPORT = "030446ba4259ca6f82a7951929f7384a6ca932b786c837c4a173d415140f0e0e"
ARCHIVE = Path(__file__).resolve().parents[1] / "history/queue-422.json"
FINAL = {"closing", "theorem"}


def original(seals):
    seen = {tag: pin for tag, pin in seals.items() if tag not in FINAL}
    require(len(seen) == 422 and key(seen) == BEFORE, "the 422 pages changed")
    return seen


def check(base, after):
    raw = read(base / "input/plan.json.gz")
    require(key(raw) == PLAN, "different plan")
    plan = {p["tag"]: p for p in raw["pages"]}
    require(
        {t for t, p in plan.items() if p["kind"] == "final"} == FINAL,
        "wrong final pages",
    )
    seals = {}
    for path in (base / "proof").glob("*/sealed.json"):
        tag = path.parent.name
        data = read(path)
        require(data["page"] == tag and data["plan"] == PLAN, "foreign seal")
        seals[tag] = key(data)
    held = original(seals)
    sample = read(ARCHIVE, REPORT)
    require(
        sample["tags"] == held == {k: seals[k] for k in plan if k not in FINAL},
        "sample",
    )
    report = sample["summary"]
    require(
        report["plan"] == PLAN
        and report["status"] == "PARTIAL ONLY"
        and report["admitted"] == BEFORE
        and report["owners"] == 1461382
        and report["pieces"] == 3698
        and report["missing"] == 0,
        "different provisional result",
    )
    if after:
        result = read(base / "composed.json")
        require(
            result["status"] == "COMPOSED"
            and result["plan"] == PLAN
            and result["missing"] == 0
            and result["owners"] == report["owners"] + 7
            and result["admitted"] == key(seals)
            and read(base / "pages.json.gz") == seals
            and seals.keys() == plan.keys(),
            "different closing result",
        )
    print("Unchanged preliminary pages", len(held), BEFORE)
    print(
        "Compared with the final composition"
        if after
        else "Preliminary comparison only"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path)
    parser.add_argument("--after", action="store_true")
    args = parser.parse_args()
    check(args.base.resolve(), args.after)
