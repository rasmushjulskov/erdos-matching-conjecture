"""Reproduce the Mac job from the independently pinned pilot and assembly stores."""

from pathlib import Path
import argparse
import json
import sqlite3

from budget import Turn
from proof import INDEX, PINS, load, write_atomic, store
from plan import SEQUENCE, SCOPE, make
from prepare import require, digest, check_inputs, lean_env, HERE
from ledger import name_inventory
import writer
import verify
import policy

CONTROL = "7b27f45c7bc6b346f522652f91540a55171e9a7fdf76e9dd357bfcc9d4dd507c"


def link(target, source):
    target.parent.mkdir(exist_ok=True, parents=True)
    if target.is_symlink():
        require(target.resolve() == source.resolve(), "different source view")
    else:
        require(source.exists() and not target.exists(), "missing or clashing path")
        target.symlink_to(source.resolve())


def choose(root, paths):
    for p in paths:
        if (root / p).is_file():
            return root / p
    raise FileNotFoundError(f"missing pilot file {paths[0]}")


def control(lab):
    for f in ("resolved", "strict"):
        record, cut = lab / f / "extremes.json", lab / f / "extremes.cuts"
        if record.is_file() and cut.is_file() and load(record)["sha256"] == PINS["extremes"]:
            require(digest(cut) == CONTROL, "wrong extreme cut set")
            return record, cut
    raise FileNotFoundError("missing stock control")


def copy_input(path, source):
    if not path.exists():
        write_atomic(path, source.read_bytes())
    require(digest(path) == digest(source), "different local input " + path.name)


def sequence(work, walk, turn):
    """Treat the proposed order only as a plan. The proof checker derives its own DAG."""
    source = walk / "application"
    for label in ("modules", "extra", "delegated", "providers"):
        copy_input(work / label, source / label)
    db = sqlite3.connect((walk / "names.sqlite").as_uri() + "?mode=ro", uri=True)
    try:
        hashes = name_inventory(db.execute("SELECT name,kind FROM inventory ORDER BY name"))
        require(all(PINS["matching"][k] == v for k, v in hashes.items()), "wrong pilot inventory")
        sql = "SELECT name FROM inventory WHERE part='application' AND kind='thm' ORDER BY name"
        write_atomic(work / "names", "".join(n + "\n" for (n,) in db.execute(sql)).encode())
    finally:
        db.close()
    out = work / "order"
    cmd, env = lean_env(work)
    with out.open("wb") as stream:
        measured = turn.run(
            [
                *cmd,
                "--run",
                HERE / "full/Sequence.lean",
                "names",
                "modules",
                "extra",
                "providers",
                "delegated",
            ],
            work / "order.log",
            out=stream,
            cwd=work,
            env=env,
        )
    require(digest(out) == SEQUENCE, "different static order")
    used = check_inputs(work, work / "order.log", load(work / "index.json"))
    names = {tuple(json.loads(x)) for x in (work / "names").read_text().splitlines()}
    pairs = [(m, tuple(n)) for m, n in map(json.loads, out.open())]
    require(
        len(pairs) == len(names) == 157058 and {n for _, n in pairs} == names, "static coverage"
    )
    print("order", len(pairs), len(used), measured, flush=True)


def native(work, turn, reference, cuts):
    require(
        not (work / "emit").exists() and digest(cuts) == CONTROL, "unverified rebuild or cut set"
    )
    info = writer.build(work, turn)
    info["test"] = writer.trial(work, turn, reference, cuts, turn.base / "fast")
    store(work / "binary.json", info)


def init(base, lab, assembly):
    base.mkdir(exist_ok=True, parents=True)
    require(not (base / "proof").exists(), "refusing to rebuild a live run")
    turn = Turn(base)
    work = base / "input"
    work.mkdir(exist_ok=True)
    source = lab / "resolved"
    require(digest(source / "index.json") == INDEX, "wrong pilot objects")
    for item in ("lib", "index.json"):
        link(work / item, source / item)
    std = choose(lab, ["pinned/standard.ndjson", "standard.ndjson"])
    require(digest(std) == verify.STANDARD, "wrong standard library")
    copy_input(work / "standard.ndjson", std)
    walk = choose(lab, ["walk/names.sqlite", "reach5/names.sqlite"]).parent
    sequence(work, walk, turn)
    make(base, assembly)
    policy.establish(work, turn)
    require(digest(work / "scope") == SCOPE, "wrong scope")
    native(work, turn, *control(lab))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("base", "pilot", "assembly"):
        parser.add_argument(name, type=Path)
    p = parser.parse_args()
    init(p.base.resolve(), p.pilot.resolve(), p.assembly.resolve())
