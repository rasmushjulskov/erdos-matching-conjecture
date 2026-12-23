"""Compile the pinned Lean writer and compare its output with the pilot."""

from pathlib import Path
import os
import shutil
import sys

from budget import Turn
from prepare import HERE, WRITER, QUOT, check_inputs, digest, lean_env, require, write
from proof import PINS, load, store

DIR = Path(__file__).resolve().parent


def build(work, turn):
    raw = Path(os.environ["EXPORT_SOURCE"])
    require(digest(raw) == WRITER, "different LeanExport")
    text = raw.read_text()
    for old, new in [
        (
            "  env : Environment\n",
            "  env : Environment\n" + (HERE / "Context.lean.inc").read_text(),
        ),
        ("let some declar := (← read).env.find? c", "let some declar := (← read).forExport c"),
        ("HashMap.emptyWithCapacity 10000000", "HashMap.emptyWithCapacity 200000"),
        (
            "mutual\n\npublic partial def dumpExprAux",
            (DIR / "Decimal.lean.inc").read_text() + "\nmutual\n\npublic partial def dumpExprAux",
        ),
        ('("natVal", s!"{i}")', '("natVal", decimalBlocks i)'),
    ]:
        require(text.count(old) == 1, "upstream writer changed")
        text = text.replace(old, new)
    (work / "SplitWriter.lean").write_text(text)
    shutil.copyfile(DIR / "Whole.lean", work / "Whole.lean")
    lean, env = lean_env(work)
    root = Path(env["LEAN_SYSROOT"])
    for mod in ["SplitWriter", "Whole"]:
        turn.run(
            [*lean, "-o", mod + ".olean", "-c", mod + ".c", mod + ".lean"],
            work / (mod + ".log"),
            cwd=work,
            env=env,
        )
    compiler = os.environ.get("CC", "/usr/bin/clang" if sys.platform == "darwin" else "cc")
    lib = str(root / "lib/lean")
    turn.run(
        [
            compiler,
            "-O3",
            "-I" + str(root / "include"),
            "-L" + lib,
            "-Wl,-rpath," + lib,
            "SplitWriter.c",
            "Whole.c",
            "-lleanshared",
            "-o",
            "emit",
        ],
        work / "link.log",
        cwd=work,
        env=env,
    )
    return {f: digest(work / f) for f in ["SplitWriter.lean", "Whole.lean", "emit"]}


def lines(path, values):
    with path.open("w") as stream:
        for x in values:
            stream.write(x + "\n")


def emit(work, temp, turn, mods, extra, cut_names, roots):
    from ledger import encode

    for label, seq in [
        ("modules", mods),
        ("overlay", extra),
        ("cuts", map(encode, cut_names)),
        ("targets", map(encode, [tuple(n.split(".")) for n in QUOT] + list(roots))),
    ]:
        lines(temp / label, seq)
    _, env = lean_env(work)
    out = temp / "raw.ndjson"
    with out.open("wb") as stream:
        return turn.run(
            [
                work / "emit",
                temp / "modules",
                temp / "overlay",
                work / "scope",
                temp / "cuts",
                temp / "targets",
            ],
            temp / "export.log",
            cwd=work,
            env=env,
            out=stream,
        )


def trial(work, turn, record, cuts, temp):
    import json

    temp.mkdir(parents=True, exist_ok=True)
    spec = load(record)
    targets = [tuple(n.split(".")) for n in spec["roots"]]
    cost = emit(work, temp, turn, spec["modules"], [], map(json.loads, cuts.open()), targets)
    check_inputs(work, temp / "export.log", load(work / "index.json"))
    sha = digest(temp / "raw.ndjson")
    print("writer check", cost, sha, flush=True)
    require(sha == PINS["extremes"], "different native output")
    info = dict(sha=sha, measure=cost)
    store(temp / "check.json", info)
    (temp / "raw.ndjson").unlink()
    return info


if __name__ == "__main__":
    base, lab = map(lambda s: Path(s).resolve(), sys.argv[1:3])
    turn = Turn(base)
    work = base / "input"
    info = build(work, turn)
    info["test"] = trial(
        work, turn, lab / "strict/extremes.json", lab / "strict/extremes.cuts", base / "fast"
    )
    write(work / "binary.json", info)
