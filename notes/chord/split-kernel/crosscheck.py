"""Compare the bounded references with a single stock export on exactly the audited roots."""

from collections import Counter
import json
from pathlib import Path
import sys
import verify
from prepare import (
    CLOSURE,
    HERE,
    NS,
    PILOTS,
    QUOT,
    WRITER,
    require,
    digest,
    check_inputs,
    lean_env,
    write,
)
from meter import run
from bounded import EXTREMES, MOD
from bridges import MORE, LEGACY, ROOTS


def crosscheck(first, second, audit, dest):
    dest.mkdir(parents=True)
    report = json.loads((audit / "report.json").read_bytes())
    roots = [NS + s + ".sign" for _, _, s in PILOTS + EXTREMES]
    require(report["status"] == "PASS" and len(report["additional"]) in [1, 2], "wrong pilot")
    mods = ["Erdos1020General.SignWitness" + k + s + "Conclusion" for _, k, s in PILOTS + EXTREMES]
    ref, _ = verify.read_catalog(first / "pilots.ndjson", dest, "first", report["reference"])
    more, _ = verify.read_catalog(
        second / "extremes.ndjson", dest, "second", report["additional"][0]["sha256"]
    )
    verify.extend(ref, more)
    if len(report["additional"]) == 2:
        roots += ROOTS
        mods += [MOD + "SignWitness" + k + s + "Conclusion" for _, k, s in MORE]
        mods += [MOD + "StampSlots4148", MOD + "SignWitness" + "".join(LEGACY) + "Conclusion"]
        third, _ = verify.read_catalog(
            second / "bridges.ndjson", dest, "third", report["additional"][1]["sha256"]
        )
        verify.extend(ref, third)
    require(report["roots"] == roots, "root list changed")
    require(verify.union_digest(ref) == report["inventory"], "wrong audit inventory")
    full = dest / "stock.ndjson"
    log = dest / "stock.log"
    lean, env = lean_env(second)
    # Recompile the unmodified stock exporter in a clean directory.
    import os
    from shutil import copyfile

    writer = Path(os.environ["EXPORT_SOURCE"])
    require(digest(writer) == WRITER, "base writer")
    (dest / "LeanExport").mkdir()
    copyfile(writer, dest / "LeanExport/Basic.lean")
    env["LEAN_PATH"] = str(dest) + ":" + env["LEAN_PATH"]
    run(
        [*lean, "-o", "LeanExport/Basic.olean", "LeanExport/Basic.lean"],
        dest / "writer.log",
        env=env,
        cwd=dest,
    )
    with full.open("wb") as f:
        cost = run(
            [*lean, "--run", HERE / "Export.lean", *mods, "--", *QUOT, *roots],
            log,
            out=f,
            cwd=dest,
            env=env,
        )
    used = check_inputs(second, log, json.loads((second / "index.json").read_bytes()))
    require(set(mods) <= set(used), "missing stock imports")
    h = digest(full)
    print("full stock export", h, cost, flush=True)
    stock, scan = verify.read_catalog(full, dest, "stock", h, piece=True)
    diff = [k for k in stock.keys() | ref.keys() if stock.get(k) != ref.get(k)]
    require(not diff, f"{len(diff)} declaration differences, examples {diff[:5]}")
    print("identical", len(stock), "declarations", flush=True)
    queries = dest / "origins.jsonl"
    queries.write_text(
        "".join(json.dumps(k, ensure_ascii=False) + "\n" for k, v in stock.items() if v[0] == "thm")
    )
    where = dest / "origins.out"
    with where.open("wb") as f:
        cost2 = run(
            [*lean, "--run", HERE / "Origins.lean", queries, *mods],
            dest / "origins.log",
            out=f,
            cwd=dest,
            env=env,
        )
    modules = where.read_text().splitlines()
    by_library = Counter(m.split(".")[0] for m in modules)
    require(
        len(modules) == report["owners"] and by_library["Mathlib"] > 0,
        "wrong theorem origin inventory",
    )
    result = dict(
        sha256=h,
        closure=CLOSURE,
        used=len(used),
        writer=WRITER,
        inventory=report["inventory"],
        bytes=full.stat().st_size,
        export=cost,
        read=scan,
        origins=cost2,
        theorem_sources=dict(by_library),
        modules_with_theorems=len(set(modules)),
        declarations=len(stock),
        diff=len(diff),
    )
    write(dest / "comparison.json", result)
    print("PASS stock comparison", result, flush=True)


if __name__ == "__main__":
    crosscheck(*(Path(x).resolve() for x in sys.argv[1:]))
