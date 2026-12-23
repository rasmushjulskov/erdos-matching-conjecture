"""Measure the last joins *conditionally*. This program can never issue a proof receipt."""

from hashlib import sha256
import json
import os
from pathlib import Path
import sys
import verify
from prepare import CLOSURE, RECEIPT, require, write, digest
from bounded import DISPATCH


def type_guard(ref):
    # Compute the expected interface directly, independently of the exporter.
    def h(tag, payload):
        encoded = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode()
        return sha256(tag.encode() + bytes([0]) + encoded).hexdigest()

    def name(n):
        d = h("name", "anonymous")
        for field in n.split("."):
            d = h("name", {"str": dict(pre=d, str=field)})
        return d

    root = DISPATCH + "StampTheorem.erdos_1020"
    target = h("expr", {"const": dict(name=name("Erdos1020.Problem"), us=[])})
    signature = h("interface", [name(root), [], target])
    require(ref[tuple(root.split("."))][:2] == ("thm", signature), "changed target type")
    # Definition digest from the pinned assembly. This is a pin, not a second
    # mathematical check of the formulation or of the upstream comparison.
    body = "de5c9997e75635df1d2f101266af92405d82e02ce9f9172f3d115b9e57fbc2c2"
    require(
        ref["Erdos1020", "Problem"][0] == "def" and ref["Erdos1020", "Problem"][2] == body,
        "changed Problem definition",
    )
    return signature


def main(work, base, assembly, dest, pin):
    dest.mkdir(parents=True)
    record = assembly / "runs/20261223-052204-low65.json"
    require(digest(record) == RECEIPT, "assembly run")
    groups = json.loads(record.read_text())["leaves"]
    roots = ["erdos_1020", "exact_problem", "all_sizes", "extremizers"]
    targets = [DISPATCH + "StampTheorem." + n for n in roots]
    earlier = {tuple((DISPATCH + f"StampSlots{g[0]}.held").split(".")) for g in groups}
    earlier.update(
        tuple((DISPATCH + "StampLow65." + n).split(".")) for n in ["final_problem", *roots[1:]]
    )
    require(len(earlier) == 376, "wrong size")
    entry = json.loads((work / "top.json").read_text())
    require(
        entry["closure"] == CLOSURE and entry["roots"] == targets and entry["sha256"] == pin,
        "wrong top",
    )
    require(digest(verify.nano()) == os.environ.get("NANODA_SHA256", verify.MAC_NANO), "kernel pin")
    standard, _ = verify.read_catalog(base / "standard.ndjson", dest, "standard", verify.STANDARD)
    data = work / "top.ndjson"
    ref, cost = verify.read_catalog(data, dest, "top", pin, piece=True)
    signature = type_guard(ref)
    axioms = {k for k, v in ref.items() if v[0] == "axiom"}
    require(axioms == earlier | verify.ALLOWED, "unexpected set of assumptions")
    verify.validate_reference(standard, {k: v for k, v in ref.items() if k not in earlier}, targets)
    try:
        verify.validate_reference(standard, ref, targets)
    except ValueError as ex:
        require("extra real axiom" in str(ex), "wrong error")
    else:
        raise ValueError("unresolved interface passed as closed")
    print("Expected rejection of the standalone claim. Timing only, 376 premises open.", flush=True)
    measurement = verify.check_kernel(
        data, dest, "conditional", pin, sorted(map(verify.dotted, axioms)), len(ref)
    )
    case = dict(
        status="CONDITIONAL ONLY",
        problem_signature=signature,
        missing=len(earlier),
        targets=targets,
        closure=CLOSURE,
        sha256=pin,
        declarations=len(ref),
        export=entry["cost"],
        size=entry["size"],
        read=cost,
        nanoda=measurement,
        stock_axioms=sorted(map(verify.dotted, verify.ALLOWED)),
        standalone_rejected=True,
        used=entry["used"],
    )
    write(dest / "conditional.json", case)
    print("CONDITIONAL ONLY", measurement, flush=True)


if __name__ == "__main__":
    main(*(Path(x).resolve() for x in sys.argv[1:5]), sys.argv[5])
