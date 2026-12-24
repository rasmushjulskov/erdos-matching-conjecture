"""Reproduce the compact record of the December 23 run, after both readers.

This only transcribes results. It neither runs a kernel nor adjudicates a
new run. The two output formats go to stdout. The input is read only.
"""

import argparse
from hashlib import sha256
import json
from pathlib import Path

from exchange import ALLOCATION
from init_coverage import key, read, refusals, require
from prefix import original


def pages(base, result):
    """The actual order has no subdivisions and each page is contiguous."""
    plan = read(base / "input/plan.json.gz")
    require(key(plan) == result["plan"], "plan")
    seals = read(base / "pages.json.gz")
    require(key(seals) == result["admitted"], "page hashes")
    original(seals)
    allocation = read(base / "assignment.json")["allocation"]
    require(key(allocation) == ALLOCATION, "different assignment")
    require(allocation.pop("plan") == result["plan"], "assignment plan")
    workers = {tag: who for who, tags in allocation.items() for tag in tags}
    require(len(workers) == sum(map(len, allocation.values())) == 424, "workers")
    require(workers.keys() == seals.keys(), "allocation")
    order, rows = [], []
    for spec in plan["pages"]:
        tag = spec["tag"]
        seal = read(base / "proof" / tag / "sealed.json")
        require(key(seal) == seals[tag] and seal["page"] == tag, "changed seal")
        n = seal["pieces"]
        order.extend(f"{tag}/{i:04d}" for i in range(n))
        rows.append(
            (
                tag,
                workers[tag],
                n,
                seal["owners"],
                len(spec.get("slots", [])),
                seal["inputs"],
                seal["cpu_s"],
                seal["peak_mb"],
                seals[tag],
            )
        )
    require(order == read(base / "order.json.gz"), "different order")
    require(key(order) == result["ordered"] and len(order) == 3700, "order digest")
    require(sum(row[4] for row in rows) == 2704, "signs")
    return rows


def report(base, result):
    logs = base / "logs"

    def log_json(name):
        text = (logs / name).read_text()
        return json.JSONDecoder().raw_decode(text[text.index("{") :])[0]

    def output(name):
        return [
            s
            for s in (logs / name).read_text().splitlines()
            if not s.startswith("turn:")
        ]

    linear = log_json("linear-final.log")
    require(result["status"] == "COMPOSED" and result["missing"] == 0, "composition")
    require(linear["status"] == "ORDER VERIFIED", "linear reader")
    for name in (result.keys() & linear.keys()) - {"status"}:
        require(result[name] == linear[name], "readers disagree on " + name)
    complete = read(base / "binding/complete.json")
    require(key(complete) == result["clean"], "binding")
    records = {}
    for job, digest in complete["jobs"].items():
        binding = read(base / "binding/jobs" / (job + ".json.gz"), digest)
        if binding["records"]:
            records[job] = binding["records"]
    labels = {"closing", "theorem"}
    final = {}
    for tag in sorted(labels):
        folder = base / "proof" / tag
        current = read(folder / "current.json")
        seal = read(folder / "sealed.json")
        require(key(current) == seal["receipts"] and len(current) == 1, "closing piece")
        piece = read(folder / "0000.json.gz", current["0000"])
        final[tag] = {
            "receipt": current["0000"],
            "kernel_input": piece["sha256"],
            "owned": [row for row in piece["entries"] if row[-1] == "own"],
        }
    init = log_json("coverage-final.log")
    require(init["admitted"] == result["admitted"], "Init coverage")
    require(init["refusals"] == refusals(base), "different failure records")
    paths = [
        "composed.json",
        "pages.json.gz",
        "order.json.gz",
        "binding/complete.json",
        "review/final/init.catalog",
        "review/linux-results.json",
        "logs/00048-proof.log",
        "logs/00049-compose.log",
        "logs/linear-final.log",
        "logs/bind-final.log",
        "logs/review-all.log",
        "logs/review-final.log",
        "logs/coverage-final.log",
        "logs/controls-all-final.log",
        "logs/exchange.log",
    ]
    return {
        "composition": result,
        "linear": linear,
        "binding": complete,
        "structural_comparisons": records,
        "last_two_pieces": final,
        "init": init,
        "init_audit": output("review-final.log"),
        "receipt_audit": output("review-all.log"),
        "binding_controls": output("controls-all-final.log"),
        "linux": log_json("exchange.log"),
        "sha256": {
            name: sha256((base / name).read_bytes()).hexdigest() for name in paths
        },
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path)
    parser.add_argument("--pages", action="store_true")
    args = parser.parse_args()
    root = args.base.resolve()
    composition = read(root / "composed.json")
    rows = pages(root, composition)
    if args.pages:
        print(
            "page",
            "worker",
            "pieces",
            "theorems",
            "signs",
            "bytes",
            "cpu_s",
            "peak_mb",
            "seal",
            sep="\t",
        )
        for row in rows:
            print(*row, sep="\t")
    else:
        print(json.dumps(report(root, composition), sort_keys=True, indent=2))
