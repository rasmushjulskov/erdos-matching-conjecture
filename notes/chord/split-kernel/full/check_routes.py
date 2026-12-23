"""Read-only controls against the five allocations and the Linux pilot receipt."""

import argparse
from copy import deepcopy
from collections import Counter
from pathlib import Path

from collect import check_export
from groups import assignments
from peer import check_stamp, page_stamp
from plan import PLAN, ordered
from balance import schedule, linux_safe, allocation_report, END, types
from proof import require, load, key
from routes import (
    REMOTE,
    NAMES,
    partition,
    expanded,
    permitted,
    validate,
    balanced,
    three_slots,
    point_tail,
)

INITIAL = "b10cec0011aba548a5193703cc1fccb4f2da0d364258ff100649d102fd40df83"
ALLOCATION = "efbd290ea4ee2bee796d07b6523079354c7930a3629f911eab75ec655488c77a"
PILOT = "7c938d83f2a5ae9a2b16fcf49b1b0e017c99479f5b59446394e4d92cc92665ef"
PLATFORM = "3e458467fbd824f0ed2b17f411bd43ecb83946de6984f743948bf67d98980de3"


def bad(f, *args):
    try:
        f(*args)
    except ValueError:
        return
    raise AssertionError(f"unrejected change to {f.__name__}")


def test(base, pilot=PILOT, platform=PLATFORM):
    plan = load(base / "input/plan.json.gz")
    require(key(plan) == PLAN, "different plan")
    old, active = partition(plan), expanded(plan)
    require(key(old) == INITIAL and key(active) == ALLOCATION, "changed route pins")
    all_pages = {p["tag"]: p for p in plan["pages"]}
    prior = {tag: who for who in NAMES for tag in old[who]}
    expected = [
        f"{who}\t{i}\t{tag}\t{assignments()[tag][0]}\t{prior[tag]}"
        for who in NAMES
        for i, tag in enumerate(active[who], 1)
    ]
    require(
        Path(__file__).with_name("routing.tsv").read_text().splitlines()[1:] == expected,
        "changed allocation report",
    )
    require(set(all_pages) == assignments().keys(), "different ownership list")
    latest = balanced(plan)
    require(schedule(plan, ordered(base / "input")[0])[0] == latest, "different cost schedule")
    require(active["linux"][:23] == latest["linux"][:23], "wrong reserved Linux prefix")
    require(
        all(linux_safe(all_pages[t], assignments()[t][0]) for t in latest["linux"]),
        "oversized Linux assignment",
    )
    require(latest["original"][-2:] == ["closing", "theorem"], "wrong final owner")
    final = three_slots(plan)
    require(
        Path(__file__).with_name("assignment.tsv").read_bytes() == allocation_report(final),
        "changed three-slot report",
    )
    require(
        final["original"] == latest["original"] and final["linux"][:107] == latest["linux"][:107],
        "disturbed live work",
    )
    for w in ("one", "two"):
        added = set(final[w]) - set(latest[w])
        require(
            len(added) == 6 and added <= set(active[w]) and added <= set(latest["linux"]),
            "unexpected transfer",
        )
        require(
            all(all_pages[t]["kind"] == "leaf" and assignments()[t][0] == 4531 for t in added),
            "different cost class",
        )
    tail = point_tail(plan)
    require(
        Path(__file__).with_name("point-tail.tsv").read_bytes() == allocation_report(tail),
        "changed point report",
    )
    require(tail["linux"] == final["linux"][:107], "changed Linux prefix")
    require(tail["original"][-2:] == END, "changed closing pages")
    suffix = set(final["linux"][107:])
    for w, count in zip(NAMES[:3], (6, 10, 14), strict=True):
        extra = set(tail[w]) - set(final[w])
        require(len(extra) == count and extra <= suffix, "wrong point handoff")
        require([t for t in tail[w] if t not in extra] == final[w], "changed earlier local order")
    require(
        all(
            all_pages[t]["kind"] == "leaf" and set(types(all_pages[t])) == {"Word"} for t in suffix
        ),
        "nonpoint in suffix",
    )
    for value in (old, active, latest, final, tail):
        validate(plan, value)
        require(
            Counter(t for w in NAMES for t in value[w]) == Counter(all_pages.keys()),
            "duplicate or missing page",
        )
        require(
            set(value["linux"]) | set(value["one"]) | set(value["two"])
            == {t for t in all_pages if t not in value["original"]},
            "nonlocal pages",
        )
        require(
            sum(assignments()[t][0] for w in NAMES for t in value[w]) == 1461389, "ownership count"
        )
    current = load(base / "assignment.json")["allocation"]
    require(current in (active, latest, final, tail), "unexpected live allocation")
    for role in NAMES:
        worker = base if role == "original" else base / "workers" / role
        paths = set(current[role])
        require(permitted(worker, plan, []) == paths, "changed live allocation")
        bad(permitted, worker, plan, ["theorem" if role != "original" else REMOTE])
        if role in ("one", "two"):
            moved = set(old[role]) - set(active[role])
            require(len(moved) == 60 and moved <= set(active["linux"]), "handoff")
            require(
                not any((worker / "proof" / t).exists() for t in set(all_pages) - paths),
                "duplicate work",
            )
        if role == "linux":
            require(
                all(p.stem in paths for p in (base / "transfers").glob("leaf-*.json")),
                "exported outside Linux list",
            )
    invalid = deepcopy(tail)
    invalid["linux"].append(final["linux"][107])
    bad(validate, plan, invalid)
    invalid = deepcopy(tail)
    invalid["one"].pop()
    bad(validate, plan, invalid)
    invalid = deepcopy(final)
    invalid["linux"].append(final["one"][-1])
    bad(validate, plan, invalid)
    invalid = deepcopy(final)
    invalid["two"].pop()
    bad(validate, plan, invalid)
    invalid = deepcopy(latest)
    invalid["one"][0], invalid["two"][0] = invalid["two"][0], invalid["one"][0]
    bad(validate, plan, invalid)
    invalid = deepcopy(latest)
    invalid["original"][-1], invalid["linux"][-1] = invalid["linux"][-1], invalid["original"][-1]
    bad(validate, plan, invalid)
    invalid = deepcopy(active)
    invalid["linux"].append("closing")
    bad(validate, plan, invalid)
    invalid = deepcopy(active)
    invalid["one"].pop()
    bad(validate, plan, invalid)
    invalid = deepcopy(active)
    invalid["one"][0], invalid["two"][0] = invalid["two"][0], invalid["one"][0]
    bad(validate, plan, invalid)
    grant = load(base / "peers" / (pilot + ".json"))
    trusted = check_stamp(grant["stamp"], platform)
    require(trusted == page_stamp(base, base / "proof" / REMOTE, REMOTE, None), "wrong pilot")
    rep = deepcopy(trusted)
    rep["kernel"]["nanoda"] = "0" * 64
    bad(check_stamp, rep, platform)
    file = base / "transfers" / (REMOTE + ".zip")
    source = load(file.with_suffix(".json"))
    check_export(file, pilot, REMOTE, source)
    bad(check_export, file, "0" * 64, REMOTE, source)
    bad(check_export, file, pilot, active["linux"][1], source)
    source["source"]["sha"] = "0" * 64
    bad(check_export, file, pilot, REMOTE, source)
    print("Five allocations cover 424 pages and 1,461,389 owners. All 17 changes rejected.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path)
    parser.add_argument("--pilot-pin", default=PILOT)
    parser.add_argument("--platform", default=PLATFORM)
    args = parser.parse_args()
    test(args.base.resolve(), args.pilot_pin, args.platform)
