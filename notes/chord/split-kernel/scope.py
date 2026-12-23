"""Isolate the matching statement from the four-output diagnostic.

This is conditional timing and a check of the boundary. It creates no owners.
"""

import os
from pathlib import Path
import sqlite3
import sys

from bounded import DISPATCH
from estimate import load
from ledger import encode, name_inventory
from meter import run
from prepare import CLOSURE, HERE, RECEIPT, digest, require, write
from upper import type_guard
import verify


def match_names(path, records, assumptions, expected):
    db = sqlite3.connect(path.as_uri() + "?mode=ro", uri=True)
    try:
        found = name_inventory(db.execute("SELECT name,kind FROM inventory ORDER BY name"))
        for field in found:
            require(found[field] == expected[field], "wrong object inventory")
        for key, (kind, _, _) in records.items():
            row = db.execute("SELECT kind FROM inventory WHERE name=?", (encode(key),)).fetchone()
            require(row == ("thm" if key in assumptions else kind,), f"wrong kind or name {key}")
    finally:
        db.close()


def check(pin, work, assembly, walk, dest):
    dest.mkdir(parents=True)
    pins = load(HERE / "pins.json")
    receipt = assembly / "runs/20261223-052204-low65.json"
    require(digest(receipt) == RECEIPT, "wrong assembly receipt")
    groups = load(receipt)["leaves"]
    leaves = {tuple((DISPATCH + f"StampSlots{g[0]}.held").split(".")) for g in groups}
    base = DISPATCH + "StampLow65.final_problem"
    assumptions = leaves | {tuple(base.split("."))}
    require(len(leaves) == len(groups) == 372, "wrong leaf inventory")
    source = work / "top.ndjson"
    ref, _ = verify.read_catalog(source, dest, "parent", pins["top"], piece=True)
    std, _ = verify.read_catalog(pin / "standard.ndjson", dest, "std", verify.STANDARD)
    proofs = [k for k, item in ref.items() if item[0] == "thm"]
    root = tuple(verify.MATCHING.split("."))
    write(dest / "plan.json", [[proofs.index(root)]])
    # Keep every proof reachable from that one root in full. No further cuts.
    write(dest / "copies.json", list(range(len(proofs))))
    project = run(
        [
            verify.reader().with_name("project"),
            source,
            dest / "plan.json",
            dest / "exports",
            dest / "copies.json",
        ],
        dest / "project.log",
    )
    part = dest / "exports/part-0000.ndjson"
    sha = digest(part)
    records, scan = verify.read_catalog(part, dest, "matching", sha, piece=True)
    require(digest(source) == pins["top"], "changed parent")
    require(all(ref.get(k) == v for k, v in records.items()), "modified closing declaration")
    signature = type_guard(records)
    axioms = {k for k, item in records.items() if item[0] == "axiom"}
    require(axioms == assumptions | verify.ALLOWED, "wrong matching inputs")
    verify.validate_reference(
        std, {k: v for k, v in records.items() if k not in assumptions}, [verify.MATCHING]
    )
    try:
        verify.validate_reference(std, records, [verify.MATCHING])
    except ValueError as ex:
        require("extra real axiom" in str(ex), "wrong rejection")
    else:
        raise ValueError("unresolved matching proof accepted")
    match_names(walk / "names.sqlite", records, assumptions, pins["matching"])
    require(digest(verify.nano()) == os.environ.get("NANODA_SHA256", verify.MAC_NANO), "kernel pin")
    cost = verify.check_kernel(
        part, dest, "conditional", sha, sorted(map(verify.dotted, axioms)), len(records)
    )
    result = dict(
        status="CONDITIONAL ONLY",
        closure=CLOSURE,
        root=verify.MATCHING,
        parent=pins["top"],
        sha256=sha,
        inventory=verify.union_digest(records),
        problem_signature=signature,
        leaves=len(leaves),
        base=base,
        missing=len(assumptions),
        standalone_rejected=True,
        declarations=len(records),
        size=part.stat().st_size,
        project=project,
        scan=scan,
        nanoda=cost,
    )
    write(dest / "scope.json", result)
    print(result["status"], len(assumptions), "matching inputs", cost)


if __name__ == "__main__":
    check(*(Path(a).resolve() for a in sys.argv[1:]))
