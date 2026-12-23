"""Rehash deliberate changes to a real kernel receipt and check them in isolation."""

import argparse
from copy import deepcopy
from pathlib import Path
import tempfile

from budget import Turn
from proof import load, key, verify, tools, official, require, store, PINS
from audit import audit_piece, restore, breakdown
from plan import PLAN, ordered
from groups import selection


def trial(base, tag, temp):
    plan = load(base / "input/plan.json.gz")
    require(key(plan) == PLAN, "plan digest")
    spec = next(s for s in plan["pages"] if s["tag"] == tag)
    folder = base / "proof" / tag
    ref, memo = restore(folder)
    rows, _ = ordered(base / "input")
    fixed = verify.read_instances(base / "input/instances.json", PINS["instances"])
    standard = official(base / "input/standard.ndjson", temp)
    signature = key(memo)
    proposed, thms = selection(spec, rows, ref, fixed, memo["raw"], memo["used"])
    require(proposed == memo, "not the expected page")
    _, parts, journal = breakdown(folder, memo["groups"])
    approved = [tools()]
    piece = next(n for n in journal if load(folder / (n + ".json.gz"))["imports"])
    own = {thms[i] for i in parts[piece]}

    def audit(parent, sha):
        return audit_piece(parent, sha, ref, spec, piece, signature, own, approved, standard, fixed)

    good = audit(folder, journal[piece])
    out = temp / (piece + ".json.gz")

    def assert_rejection(what, expected, change):
        record = deepcopy(good)
        change(record)
        require(record != good, "control changed nothing")
        # Pass the changed hash on purpose. The *inner* check must fail.
        sig = store(out, record)
        try:
            audit(temp, sig)
        except ValueError as err:
            require(expected in str(err), "wrong failure: " + str(err))
            print("rejected", what, flush=True)
            return
        raise ValueError("missed alteration " + what)

    def row(r, role):
        return next(e for e in r["entries"] if e[-1] == role)

    def remove(r):
        r["entries"].remove(row(r, "own"))
        r["declared"] -= 1
        r["owners"] -= 1

    zero = "0" * 64
    assert_rejection("import type", "changed import", lambda r: row(r, "use").__setitem__(2, zero))
    assert_rejection(
        "proof term", "changed declaration", lambda r: row(r, "own").__setitem__(3, zero)
    )
    assert_rejection(
        "proof role", "changed proof role", lambda r: row(r, "own").__setitem__(4, "repeat")
    )
    assert_rejection("missing owner", "wrong theorem group", remove)
    assert_rejection(
        "foreign axiom", "foreign declaration", lambda r: row(r, "use").__setitem__(0, ["Unlisted"])
    )
    assert_rejection(
        "permission", "partition or permissions", lambda r: r["policy"].append("Unlisted")
    )
    assert_rejection("version", "context", lambda r: r["tools"].update(version="other"))
    assert_rejection("wrong binary", "unapproved", lambda r: r["tools"].update(nanoda=zero))
    assert_rejection("source index", "context", lambda r: r.update(source_index=zero))
    assert_rejection("worker failure", "failed or oversized", lambda r: r["nanoda"].update(exit=1))
    assert_rejection("memory", "failed or oversized", lambda r: r["nanoda"].update(rss_mb=12001))
    require(audit(folder, journal[piece]) == good, "original changed")
    print("original accepted before and after", tag, piece, journal[piece], flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path)
    parser.add_argument("--page", default="poly")
    args = parser.parse_args()
    base = args.base.resolve()
    turn = Turn(base)
    with tempfile.TemporaryDirectory(dir=base, prefix="changed-") as name:
        trial(base, args.page, Path(name))
