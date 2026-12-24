"""Collect portable, compact measurements after the kernel audit. No proof credit."""

import json
from pathlib import Path
import sqlite3
import sys
import verify
from prepare import CLOSURE, HERE, RECEIPT, require, digest, write, NS
from bridges import LEAF
from leaf8 import LEAF as EIGHT
from ledger import encode, name_inventory
from estimate import estimate, load


def compact_export(record):
    keys = ["roots", "size", "sha256", "cost", "driver", "writer", "objects", "proposed_cuts"]
    result = {k: record[k] for k in keys if k in record}
    count = record["used"]
    result["used"] = len(count) if isinstance(count, list) else count
    return result


def entries(path):
    with path.open() as f:
        return {tuple(key): (kind, sig, body) for key, kind, sig, body in map(json.loads, f)}


def compare_samples(full, other, top, walk, expected):
    """This relates both experiments to the intended statement. No new proof receipt."""
    shared = full.keys() & other.keys()
    require(all(full[n] == other[n] for n in shared), "conflicting proofs across samples")
    combined = full | other
    boundary = set()
    for k in top.keys() & combined.keys():
        if top[k][0] == "axiom" and combined[k][0] == "thm":
            require(top[k][1] == combined[k][1], "different top signature")
            boundary.add(verify.dotted(k))
        else:
            require(top[k] == combined[k], "conflicting top declaration")
    require(boundary == {LEAF, EIGHT}, "unexpected top overlap")
    with_db = sqlite3.connect((walk / "names.sqlite").as_uri() + "?mode=ro", uri=True)
    try:
        names = name_inventory(with_db.execute("SELECT name,kind FROM inventory ORDER BY name"))
        for field in names:
            require(names[field] == expected[field], "changed object inventory")
        for k, (kind, _, _) in combined.items():
            row = with_db.execute(
                "SELECT kind FROM inventory WHERE name=?", (encode(k),)
            ).fetchone()
            require(row == (kind,), f"sample declaration outside target {k}")
    finally:
        with_db.close()
    return dict(
        common_declarations=len(shared),
        names_in_target=len(combined),
        matching_interfaces=sorted(boundary),
    )


def collect(pin, work, check, stock, upper, controls, census, output, batch, walk):
    pins = load(HERE / "pins.json")
    report = load(check / "audit/report.json")
    comparison = load(stock / "comparison.json")
    conditions = load(upper / "conditional.json")
    leaf = load(check / "leaf.json")
    tests = load(controls / "controls.json")
    all_names = load(walk / "inventory.json")
    eight = load(batch / "batch.json")
    require(
        all_names["status"] == "INVENTORY ONLY"
        and all_names["root"] == verify.MATCHING
        and all_names["closure"] == CLOSURE
        and all_names["sample"]["inventory"] == pins["sample_inventory"]
        and all_names["driver"] == digest(HERE / "Reach.lean"),
        "invalid dependency walk",
    )
    verify.compare_scope(all_names, pins["matching"])
    require(
        eight["audit"]["reference"] == eight["input"]["sha256"] == pins["batch"]
        and eight["input"]["instances"] == eight["policy"]["sha256"] == pins["batch_instances"],
        "invalid eight-point batch",
    )
    require(
        report["status"] == "PASS"
        and report["declarations"] == comparison["declarations"]
        and report["inventory"] == comparison["inventory"] == leaf["inventory"]
        and comparison["inventory"] == pins["sample_inventory"]
        and comparison["sha256"] == pins["stock"]
        and comparison["diff"] == 0,
        "mismatched stock comparison",
    )
    require(
        conditions["missing"] == 376
        and conditions["standalone_rejected"]
        and conditions["sha256"] == leaf["top"] == pins["top"],
        "wrong upper control",
    )
    require(tests["paged"] and len(tests["rejected"]) == 19, "controls missing")
    full = entries(stock / "stock.catalog")
    top = entries(upper / "top.catalog")
    eight_reference = entries(batch / "original.catalog")
    require(
        verify.union_digest(eight_reference) == eight["audit"]["inventory"], "wrong batch reference"
    )
    overlap_stats = compare_samples(full, eight_reference, top, walk, all_names)
    require(verify.union_digest(full) == report["inventory"], "wrong stock catalog")
    overlap = set(full) & top.keys()
    interfaces = []
    for name in overlap:
        if full[name][0] == "thm" and top[name][0] == "axiom":
            require(full[name][1] == top[name][1], "different interface")
            interfaces.append(verify.dotted(name))
        else:
            require(full[name] == top[name], f"conflicting upper entry {name}")
    require(interfaces == [LEAF], "wrong set of supplied upper imports")
    key = tuple((NS + "S9ed18a7dd.sign").split("."))
    consumed = entries(check / "audit" / ("part-%04d.catalog" % leaf["owner"]))
    require(
        consumed[key][:2] == ("axiom", full[key][1])
        and report["root_owners"][verify.dotted(key)] in report["pieces"][leaf["owner"]]["depends"],
        "the tested sign was not consumed by the tested leaf",
    )
    exports = [
        compact_export(load(f))
        for f in [pin / "pilots.json", work / "extremes.json", work / "bridges.json"]
    ]
    require(
        [p["sha256"] for p in exports] == [pins[k] for k in ["pilots", "extremes", "bridges"]],
        "wrong reference",
    )
    sizes = []
    for i, folder in enumerate(["first", "second", "third"]):
        inputs = sum(rec["size"] for rec in report["pieces"] if rec["page"] == i)
        sizes.append(
            dict(
                reference=exports[i]["size"],
                projected=inputs,
                staged=inputs + exports[i]["size"],
                split=load(check / folder / "cost.json"),
            )
        )
    costs = [p["nanoda"] for p in report["pieces"]]
    db = (check / "audit/declarations.sqlite").stat().st_size
    metrics = dict(
        nanoda_cpu=round(sum(x["cpu"] for x in costs), 3),
        max_rss_mb=max(x["rss_mb"] for x in costs),
        max_footprint_mb=max(x["footprint_mb"] for x in costs),
        repeated=sum(len(r["rechecked"]) for r in report["pieces"]),
        largest_staged_page=max(p["staged"] for p in sizes),
        database_bytes=db,
        pages=sizes,
        matching_upper_entries=len(overlap),
        supplied_upper_premises=interfaces,
    )
    slots = sum(
        (
            load(f)
            for f in [pin / "slots.json", work / "extreme-slots.json", work / "bridge-slots.json"]
        ),
        [],
    )
    require(
        len({s["slot"] for s in slots}) == 10 and all(s["root"] in report["roots"] for s in slots),
        "wrong slot addresses",
    )
    data = load(census)
    require(data["closure"] == comparison["closure"] == CLOSURE, "wrong census")
    policy = load(work / "instance-scope.json")
    require(policy["sha256"] == pins["instances"], "wrong instance policy")
    result = dict(
        closure=CLOSURE,
        assembly_receipt=RECEIPT,
        stock=comparison,
        slots=slots,
        policy=policy,
        exports=exports,
        conditional=conditions,
        controls=tests,
        leaf=leaf,
        summary=metrics,
        audit=report,
        audit_file_sha256=digest(check / "audit/report.json"),
        census=data,
        estimate=estimate(data, check, exports, conditions, batch),
        independent_batch=eight,
        object_walk=all_names,
        overlap=overlap_stats,
    )
    write(output, result)
    print("summary", metrics)
    print("scenarios", result["estimate"]["scenarios"])


if __name__ == "__main__":
    collect(*(Path(x).resolve() for x in sys.argv[1:]))
