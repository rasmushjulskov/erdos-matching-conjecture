"""Exercise the clean-job admission checks on copies of a locally bound receipt.

This never reads or writes the independent builder's working directories.
It grants no proof credit. Run first on a shared job, then on a dependent
job to check the exact predecessor hashes as well.
"""

import argparse
from pathlib import Path

from bind import build_inputs, collect
from clean import inventory, summary_hashes
from proof import load, require


def rejected(label, message, check, *args):
    try:
        check(*args)
    except ValueError as exc:
        require(message in str(exc), f"{label} failed for another reason: {exc}")
        return
    raise ValueError(f"{label} accepted")


def controls(base, job):
    index = inventory(base)
    build = build_inputs(base, index)
    require(job in build.jobs, "unknown job")
    summary, bound = collect(base, index, full=False)
    require(job in summary["jobs"], "no local comparison for " + job)
    record = load(base / "binding/jobs" / (job + ".json.gz"))
    receipt = record["receipt"]
    previous = {m: bound[m] for m in build.ancestors[job]}
    rows = receipt["modules"]
    name = min(rows)
    entry = rows[name]
    original = build.audit(job, receipt, previous)
    require(original == {n: bound[n] for n in rows}, "initial object table")
    count = 0

    def bad(label, message, **changes):
        nonlocal count
        rejected(label, message, build.audit, job, {**receipt, **changes}, previous)
        count += 1

    def change(**edits):
        return {**rows, name: {**entry, **edits}}

    for field in ("job", "plan", "tools", "status"):
        bad(field, "wrong build", **{field: None})
    bad(
        "missing module",
        "job coverage",
        modules={m: v for m, v in rows.items() if m != name},
    )
    bad("different source", "bad object", modules=change(source=""))
    bad("missing public object", "bad object", modules=change(objects={}))
    bad("malformed hash", "bad object", modules=change(objects={".olean": "x"}))
    incomplete = {".olean": "1" * 64, ".olean.private": "2" * 64}
    bad("missing server layer", "incomplete object", modules=change(objects=incomplete))
    bad("self predecessor", "job coverage", used={**previous, name: original[name]})
    if previous:
        dep = min(previous)
        bad(
            "missing import",
            "job coverage",
            used={n: v for n, v in previous.items() if n != dep},
        )
        files = previous[dep]
        wrong = "1" * 64 if files[".olean"] == "0" * 64 else "0" * 64
        other = {**files, ".olean": wrong}
        bad(
            "changed input bytes",
            "wrong object predecessor",
            used={**previous, dep: other},
        )

    # Toggle one comparison obligation. Even a well-formed record with the
    # right file list must cover exactly the modules with different bytes.
    reported = dict(record["records"])
    if name in reported:
        del reported[name]
    else:
        reported[name] = [1]
    rejected(
        "comparison coverage",
        "incomplete comparison",
        summary_hashes,
        job,
        receipt,
        reported,
        index,
    )
    print(
        job,
        len(rows),
        "modules",
        len(previous),
        "imports",
        count + 1,
        "changes rejected",
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path)
    parser.add_argument("job")
    args = parser.parse_args()
    controls(args.base.resolve(), args.job)
