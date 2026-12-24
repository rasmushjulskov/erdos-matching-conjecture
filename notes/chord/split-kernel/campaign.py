"""Check the real sample, in order, without trusting any prior positive receipt."""

import argparse
import json
from pathlib import Path
from prepare import require, write
from bounded import EXTREMES, earlier
from bridges import LEAF, ROOTS, project
from pilot import projections
import verify


def audit(pin, work, dest, pins):
    fixed = verify.read_instances(work / "instances.json", pins["instances"])

    def chunks():
        roots, files = projections(pin, dest / "first", pins["pilots"], fixed=fixed)
        yield pin / "pilots.ndjson", pins["pilots"], roots, files
        previous = {tuple(n) for n in earlier(dest / "first/input.catalog")}
        if "extremes" in pins:
            roots2, files2 = projections(
                work, dest / "second", pins["extremes"], "extremes", EXTREMES, previous, fixed
            )
            yield work / "extremes.ndjson", pins["extremes"], roots2, files2
            previous.update(tuple(n) for n in earlier(dest / "second/input.catalog"))
        if "bridges" in pins:
            require("extremes" in pins, "third page needs second")
            files3 = project(work, dest / "third", pins["bridges"], fixed, previous)
            yield work / "bridges.ndjson", pins["bridges"], ROOTS, files3

    result = verify.pages(pin / "standard.ndjson", chunks(), dest / "audit", fixed=fixed)
    require(result["instance_theorems"] > 0, "empty instance inventory")
    if "bridges" in pins:
        match_top(work, dest, result, pins)


def match_top(work, dest, result, pins):
    # A conditional closing step does not supply the proof of any of its inputs.
    name = tuple(LEAF.split("."))
    index, _ = verify.read_catalog(work / "top.ndjson", dest, "top", pins["top"], piece=True)
    leaf, _ = verify.read_catalog(
        work / "bridges.ndjson", dest, "bridge", pins["bridges"], piece=True
    )
    require(
        index[name][:2] == ("axiom", leaf[name][1]) and leaf[name][0] == "thm",
        "upper type mismatch",
    )
    rec = dict(
        name=LEAF,
        inventory=result["inventory"],
        interface=leaf[name][1],
        top=pins["top"],
        bridge=pins["bridges"],
        owner=result["root_owners"][LEAF],
    )
    write(dest / "leaf.json", rec)
    print("PASS matching interface", LEAF, flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("pinned", type=Path)
    p.add_argument("resolved", type=Path)
    p.add_argument("destination", type=Path)
    p.add_argument("pins", type=Path)
    p.add_argument("--pages", type=int, choices=[1, 2, 3], default=3)
    a = p.parse_args()
    pins = json.loads(a.pins.read_text())
    for k in ["pilots", "extremes", "bridges"][a.pages :]:
        pins.pop(k, None)
    audit(a.pinned.resolve(), a.resolved.resolve(), a.destination.resolve(), pins)
