"""Generate bounded-size references without modifying the toolchain or repository sources.

The generated writer only changes lookup, so an earlier theorem can be
emitted with the normal axiom encoder. A separate checker must discharge it.
"""

import json
import os
from pathlib import Path
import sys

from prepare import (
    CLOSURE,
    HERE,
    QUOT,
    WRITER,
    bank,
    check_inputs,
    digest,
    lean_env,
    require,
    write,
)
from meter import run

EXTREMES = [
    (2958, "Word", "W5x7Small"),
    (1732, "Strip", "Sa210aeb5a"),
    (712, "Rect", "R9f8321f82"),
    (950, "Rect", "W04b486774"),
]
DISPATCH = "Erdos1020.Stamp.Dispatch."
MOD = "Erdos1020General."


def compile_writer(work):
    lean, env = lean_env(work)
    writer = Path(os.environ["EXPORT_SOURCE"])
    require(digest(writer) == WRITER, "base writer")
    raw = writer.read_text()
    for before, after in [
        (
            "  env : Environment\n",
            "  env : Environment\n" + (HERE / "Context.lean.inc").read_text(),
        ),
        ("let some declar := (← read).env.find? c", "let some declar := (← read).forExport c"),
        ("HashMap.emptyWithCapacity 10000000", "HashMap.emptyWithCapacity 200000"),
    ]:
        require(raw.count(before) == 1, "writer changed")
        raw = raw.replace(before, after)
    (work / "SplitWriter.lean").write_text(raw)
    stats = run(
        [*lean, "-o", "SplitWriter.olean", "SplitWriter.lean"],
        work / "writer.log",
        env=env,
        cwd=work,
    )
    print("writer", stats, flush=True)
    stats = run([*lean, HERE / "Bounded.lean"], work / "driver.log", env=env, cwd=work)
    print("driver", stats, flush=True)


def emit(work, label, modules, roots, cuts, overlay=()):
    lean, env = lean_env(work)
    index = json.loads((work / "index.json").read_bytes())
    path = work / (label + ".ndjson")
    log = work / (label + ".log")
    earlier = work / (label + ".cuts")
    extra = work / (label + ".overlay")
    earlier.write_text("".join(sorted(json.dumps(n, ensure_ascii=False) + "\n" for n in cuts)))
    extra.write_text("".join(m + "\n" for m in overlay))
    with path.open("wb") as f:
        cost = run(
            [*lean, "--run", HERE / "Bounded.lean", earlier, extra, *modules, "--", *QUOT, *roots],
            log,
            out=f,
            cwd=work,
            env=env,
        )
    print(label, cost, path.stat().st_size, flush=True)
    used = check_inputs(work, log, index)
    require(set(modules + list(overlay)) <= set(used), "wrong imports")
    record = dict(
        roots=roots,
        modules=modules,
        overlay=list(overlay),
        closure=CLOSURE,
        used=len(used),
        size=path.stat().st_size,
        sha256=digest(path),
        cost=cost,
        proposed_cuts=len(cuts),
        writer=digest(work / "SplitWriter.lean"),
        driver=digest(HERE / "Bounded.lean"),
    )
    write(path.with_suffix(".json"), record)
    return record


def earlier(catalog, fixed=frozenset()):
    return [
        path
        for path, kind, _, _ in map(json.loads, catalog.read_bytes().splitlines())
        if kind == "thm" and tuple(path) not in fixed
    ]


def extremes(work, assembly, first, fixed):
    table = {k: e["source"] for k, e in json.loads((work / "index.json").read_bytes()).items()}
    targets = bank(assembly, EXTREMES, table)
    write(work / "extreme-slots.json", targets)
    emit(
        work,
        "extremes",
        [p["module"] for p in targets],
        [p["root"] for p in targets],
        earlier(first, fixed),
    )


def top(work):
    index = json.loads((work / "index.json").read_bytes())
    import re

    leaves = sorted(n for n in index if re.fullmatch(r"Erdos1020General\.StampSlots[0-9]+", n))
    nodes = sorted(
        n for n in index if re.fullmatch(r"Erdos1020General\.StampHeld[0-9]+To[0-9]+", n)
    )
    require(len(leaves) == 372, "leaf list")
    overlay = leaves + nodes + [MOD + "StampClosing", MOD + "StampTheorem"]
    mods = [MOD + n for n in ["StampLow65Final", "StampHeldSlots"]]
    cases = [DISPATCH + n.split(".")[-1] + ".held" for n in leaves]
    more = ["exact_problem", "all_sizes", "extremizers"]
    stops = cases + [DISPATCH + "StampLow65." + n for n in ["final_problem", *more]]
    targets = [DISPATCH + "StampTheorem." + n for n in ["erdos_1020", *more]]
    emit(work, "top", mods, targets, [s.split(".") for s in stops], overlay)


if __name__ == "__main__":
    mode, folder, *args = sys.argv[1:]
    work = Path(folder).resolve()
    if mode == "compile":
        compile_writer(work)
    elif mode == "extremes":
        from verify import read_instances

        extremes(
            work,
            *(Path(p).resolve() for p in args[:-1]),
            read_instances(work / "instances.json", args[-1]),
        )
    elif mode == "top":
        top(work)
    else:
        raise SystemExit("compile | extremes | top")
