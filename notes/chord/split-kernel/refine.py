"""Repeat the real audit from zero, splitting the large tables at theorem boundaries.

No previous audit record is read. The seed pieces serve only as an untrusted
partition plan. Both experiments must recover the same stock inventory.
"""

import json
from pathlib import Path
import sys

import verify
from bridges import ROOTS
from bounded import EXTREMES
from prepare import NS, HERE, PILOTS, digest, require, write
from meter import run


# Indices within the first measurement run, never the numerical slot numbers.
CAPS = {4: 64, 14: 64, 15: 360}


def regroup(source, dest, nth, fixed, known):
    dest.mkdir()
    decls, scan = verify.read_catalog(source, dest, "source", digest(source), piece=True)
    names = [name for name, item in decls.items() if item[0] == "thm"]
    fresh = [j for j, n in enumerate(names) if n not in known]
    require(fresh and (set(names) & known) <= fixed, "unplanned repeats in parent")
    known.update(names)
    record = dict(seed=nth, read=scan, original=digest(source), new_owners=len(fresh))
    if nth not in CAPS:
        return [source], record
    count = CAPS[nth]
    plan = [fresh[i : i + count] for i in range(0, len(fresh), count)]
    write(dest / "plan.json", plan)
    write(dest / "fixed.json", [i for i, n in enumerate(names) if n in fixed])
    cost = run(
        [
            verify.reader().with_name("project"),
            source,
            dest / "plan.json",
            dest / "exports",
            dest / "fixed.json",
        ],
        dest / "project.log",
    )
    files = sorted((dest / "exports").glob("part-*.ndjson"))
    require(len(files) == len(plan), "refinement lost a piece")
    record.update(projection=cost, limit=count)
    return files, record


def refine(pin, work, seed, dest):
    pins = json.loads((HERE / "pins.json").read_text())
    fixed = verify.read_instances(work / "instances.json", pins["instances"])
    sources = [
        (
            pin / "pilots.ndjson",
            pins["pilots"],
            [NS + s + ".sign" for _, _, s in PILOTS],
            "first",
            4,
        ),
        (
            work / "extremes.ndjson",
            pins["extremes"],
            [NS + s + ".sign" for _, _, s in EXTREMES],
            "second",
            5,
        ),
        (work / "bridges.ndjson", pins["bridges"], ROOTS, "third", 7),
    ]
    dest.mkdir(parents=True)
    records = []

    def pages():
        known = set()
        for path, sha, roots, group, expected in sources:
            raw = sorted((seed / group / "exports").glob("part-*.ndjson"))
            require(len(raw) == expected, "wrong input partition")
            parts = []
            for source in raw:
                i = len(records)
                files, record = regroup(source, dest / f"group-{i:02}", i, fixed, known)
                parts.extend(files)
                record["parts"] = len(files)
                records.append(record)
            yield path, sha, roots, parts

    result = verify.pages(pin / "standard.ndjson", pages(), dest / "audit", fixed=fixed)
    require(result["inventory"] == pins["sample_inventory"], "different declaration inventory")
    items = result["pieces"]
    at = 0
    for r in records:
        subset = items[at : at + r["parts"]]
        require(sum(p["proof_count"] for p in subset) == r["new_owners"], "wrong proof group")
        r.update(
            first=at,
            inputs=sum(p["size"] for p in subset),
            peak_mb=max(max(p["nanoda"]["footprint_mb"], p["nanoda"]["rss_mb"]) for p in subset),
            cpu_s=round(sum(p["nanoda"]["cpu"] for p in subset), 3),
        )
        at += r["parts"]
    require(at == len(items), "missing measurement")
    info = dict(
        audit_sha256=digest(dest / "audit/report.json"),
        inventory=result["inventory"],
        declarations=result["declarations"],
        owners=result["owners"],
        axioms=result["axioms"],
        total_cpu_s=round(sum(r["cpu_s"] for r in records), 3),
        peak_mb=max(r["peak_mb"] for r in records),
        total_input=sum(r["inputs"] for r in records),
        groups=records,
        pieces=[
            dict(
                index=q["index"],
                sha256=q["sha256"],
                nanoda=q["nanoda"],
                size=q["size"],
                owners=q["proof_count"],
                imports=q["imported"],
            )
            for q in items
        ],
    )
    write(dest / "refined.json", info)
    print(
        "New grouping",
        len(items),
        "pieces, peak MB",
        info["peak_mb"],
        "CPU seconds",
        info["total_cpu_s"],
        flush=True,
    )


if __name__ == "__main__":
    refine(*(Path(a).resolve() for a in sys.argv[1:]))
