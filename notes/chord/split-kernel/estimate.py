"""A workload model, with sample indices and assumptions exposed. No proof input."""

from collections import Counter
import json
from statistics import mean
from prepare import require


def load(path):
    return json.loads(path.read_bytes())


def estimate(census, check, sources, upper, batch=None):
    report = load(check / "audit/report.json")
    require(report["status"] == "PASS" and len(report["pieces"]) == 16, "expected 16-piece sample")
    p = report["pieces"]
    cases = census["cases"]

    def count(k, lo, hi):
        return sum(v for m, v in cases[k]["bucket_mb"].items() if lo <= int(m) <= hi)

    # Bucket boundaries are in decimal MB of sign-specific primary objects.
    # An index below is an index into report.pieces, not a slot number.
    classes = [
        ("point-small", count("Word", 1, 2), [1]),
        ("point-large", count("Word", 4, 4), [5]),
        ("strip-small", count("Strip", 14, 15), [10]),
        ("strip-medium", count("Strip", 25, 25), [2, 12]),
        ("strip-large", count("Strip", 32, 32), [6]),
        ("rectangle-small", sum(count(k, 36, 36) for k in ("Rect-R", "Rect-W")), [11]),
        ("rectangle-large", sum(count(k, 48, 49) for k in ("Rect-R", "Rect-W")), [3, 7, 8]),
    ]
    require(sum(c for _, c, _ in classes) == census["slots"] == 2704, "unclassified sign")

    def aggregate(rows):
        totals = Counter()
        for _, n, index in rows:
            for field, measure in [
                ("nanoda_s", lambda r: r["nanoda"]["cpu"]),
                ("inventory_s", lambda r: r["read"]["cpu"]),
                ("proofs", lambda r: r["proof_count"]),
                ("projected_bytes", lambda r: r["size"]),
                (
                    "metadata_bytes",
                    lambda r: sum(
                        f.stat().st_size for f in (check / "audit").glob(f"part-{r['index']:04}.*")
                    ),
                ),
            ]:
                totals[field] += n * mean(measure(p[i]) for i in index)
        return {k: round(v, 2) for k, v in totals.items()}

    sign = aggregate(classes)
    legacy = census["legacy"]
    shared = [
        ("initial", 1, [0]),
        ("more-words", 10, [4]),
        ("strip-agreements", 13, [9]),
        ("earlier-support", 13, [14]),
    ]
    shared_cost = aggregate(shared)
    leaves = census["leaves"]
    require(leaves == 372 and legacy["count"] == 65, "changed layout")
    # The first page contains the initial library. Use only the following pages
    # to cost recurring export, parsing and projection per projected byte.
    overhead = []
    for n, key in [(1, "second"), (2, "third")]:
        size = sum(q["size"] for q in p if q["page"] == n)
        costs = load(check / key / "cost.json")
        cpu = (
            sources[n]["cost"]["cpu"]
            + sum(x["cpu"] for x in costs.values())
            + report["additional"][n - 1]["read"]["cpu"]
        )
        overhead.append(
            dict(cpu_s_per_mb=cpu * 1e6 / size, raw_per_projected=sources[n]["size"] / size)
        )
    # When a second, independent run is supplied, use its eight-point join
    # to price the eight-sign end of the range. Sign costs are still charged
    # only once from the first experiment. Never add two proof inventories.
    single = aggregate([("one", 1, [13])])
    if batch is not None:
        record = load(batch / "batch.json")
        require(
            record["slots"] == list(range(1069, 1077)) and record["audit"]["status"] == "PASS",
            "wrong batch",
        )
        last = record["audit"]["pieces"][-1]
        eight = dict(
            nanoda_s=last["nanoda"]["cpu"],
            inventory_s=last["read"]["cpu"],
            proofs=last["proof_count"],
            projected_bytes=last["size"],
            metadata_bytes=sum(f.stat().st_size for f in (batch / "audit").glob("part-0009.*")),
        )
    else:
        eight = {k: v * 8 for k, v in single.items()}
    models = []
    for old, unit in [(legacy["bytes"] / legacy["sample"], min), (65, max)]:
        other = aggregate([("legacy", old, [15])])
        leaf = {k: leaves * unit(single[k], eight[k]) for k in single}
        cost = Counter(sign) + Counter(other) + Counter(shared_cost) + Counter(leaf)
        sec = unit(x["cpu_s_per_mb"] for x in overhead)
        ratio = unit(x["raw_per_projected"] for x in overhead)
        extra = sec * cost["projected_bytes"] / 1e6
        total = (
            extra
            + cost["nanoda_s"]
            + cost["inventory_s"]
            + upper["nanoda"]["cpu"]
            + upper["export"]["cpu"]
            + upper["read"]["cpu"]
        ) / 3600
        models.append(
            dict(
                leaves=leaves,
                joins_nanoda_h=round(leaf["nanoda_s"] / 3600, 3),
                earlier_sign_equivalents=round(old, 2),
                nanoda_h=round(cost["nanoda_s"] / 3600, 2),
                processing_h=round((extra + cost["inventory_s"]) / 3600, 2),
                subtotal_h=round(total, 2),
                projected_gb=round(cost["projected_bytes"] / 1e9, 2),
                raw_gb=round(ratio * cost["projected_bytes"] / 1e9, 2),
                metadata_gb=round(cost["metadata_bytes"] / 1e9, 2),
            )
        )
    return dict(
        note="Measured classes with modeled schedules and leaf joins. Static analytic base, clean build, queue waits and retries excluded.",
        bins=classes,
        batch_measured=batch is not None,
        one=single,
        eight=eight,
        signs=sign,
        shared_assumptions=shared,
        shared_cost=shared_cost,
        overhead=overhead,
        scenarios=models,
    )
