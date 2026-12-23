"""Independent, self-contained eight-point leaf check for the cost of joining a full batch."""

import json
from pathlib import Path
import sys
from prepare import (
    CLOSURE,
    HERE,
    NS,
    QUOT,
    RECEIPT,
    WRITER,
    bank,
    check_inputs,
    digest,
    lean_env,
    require,
    write,
)
from bounded import MOD, DISPATCH
from meter import run
from instances import collect
import verify

SLOTS = [(1069 + i, "Word", f"W4x{i + 5}Far") for i in range(8)]
LEAF = DISPATCH + "StampSlots1069.held"


def generate(pin, work, assembly, dest):
    rec = assembly / "runs/20261223-052204-low65.json"
    require(
        digest(rec) == RECEIPT
        and [i for i, _, _ in SLOTS] in json.loads(rec.read_text())["leaves"],
        "different batch",
    )
    index = json.loads((work / "index.json").read_text())
    slots = bank(assembly, SLOTS, {k: e["source"] for k, e in index.items()})
    dest.mkdir(parents=True)
    for name in ["index.json", "lib"]:
        (dest / name).symlink_to((work / name).resolve())
    mods = [MOD + "StampSlots1069"]
    collect(dest, mods)
    lean, env = lean_env(dest)
    require(digest(pin / "LeanExport/Basic.lean") == WRITER, "stock export source")
    env["LEAN_PATH"] = str(pin) + ":" + env["LEAN_PATH"]
    source = dest / "leaf.ndjson"
    with source.open("wb") as f:
        cost = run(
            [*lean, "--run", HERE / "Export.lean", *mods, "--", *QUOT, LEAF],
            dest / "leaf.log",
            out=f,
            cwd=dest,
            env=env,
        )
    used = check_inputs(work, dest / "leaf.log", index)
    require({s["module"] for s in slots} <= set(used), "missing receipt")
    desc = dict(
        closure=CLOSURE,
        used=len(used),
        sha256=digest(source),
        instances=digest(dest / "instances.json"),
        writer=WRITER,
        export=cost,
        bytes=source.stat().st_size,
    )
    write(dest / "leaf.json", desc)
    print("eight-point stock export", desc, flush=True)


def audit(pin, work, desk, out, sha, instances):
    out.mkdir(parents=True)
    fixed = verify.read_instances(desk / "instances.json", instances)
    source = desk / "leaf.ndjson"
    declarations, scan = verify.read_catalog(source, out, "original", sha, piece=True)
    keys = [key for key, v in declarations.items() if v[0] == "thm"]
    groups = [[] for _ in range(10)]
    for j, key in enumerate(keys):
        n = verify.dotted(key)
        group = 9 if "StampSlots1069" in n else 0
        for g, (_, _, s) in enumerate(SLOTS, 1):
            if NS + s + "." in n or "SignWitnessWord" + s in n:
                require(group == 0, "bad group")
                group = g
        groups[group].append(j)
    require(all(groups), "unfilled group")
    write(out / "plan.json", groups)
    write(out / "copies.json", [j for j, n in enumerate(keys) if n in fixed])
    cost = run(
        [
            verify.reader().with_name("project"),
            source,
            out / "plan.json",
            out / "exports",
            out / "copies.json",
        ],
        out / "projection.log",
    )
    parts = sorted((out / "exports").glob("part-*.ndjson"))
    require(len(parts) == 10, "wrong piece count")
    result = verify.verify(
        pin / "standard.ndjson", source, sha, [LEAF], parts, out / "audit", fixed=fixed
    )
    require(
        result["root_owners"] == {LEAF: 9}
        and result["inventory"] == verify.union_digest(declarations),
        "wrong leaf",
    )
    top_pin = json.loads((HERE / "pins.json").read_text())["top"]
    top, _ = verify.read_catalog(work / "top.ndjson", out, "upper", top_pin, piece=True)
    key = tuple(LEAF.split("."))
    require(top[key][:2] == ("axiom", declarations[key][1]), "different slot interface")
    consumed, _ = verify.read_catalog(
        parts[9], out, "joined", result["pieces"][9]["sha256"], piece=True
    )
    for i, (_, _, s) in enumerate(SLOTS, 1):
        addr = tuple((NS + s + ".sign").split("."))
        require(
            consumed[addr][:2] == ("axiom", declarations[addr][1])
            and i in result["pieces"][9]["depends"],
            "wrong sign",
        )
    info = dict(
        input=json.loads((desk / "leaf.json").read_text()),
        policy=json.loads((desk / "instance-scope.json").read_text()),
        slots=[i for i, _, _ in SLOTS],
        signature=declarations[key][1],
        projection=cost,
        scan=scan,
        audit=result,
    )
    write(out / "batch.json", info)
    print("PASS eight-point interface", LEAF, flush=True)


if __name__ == "__main__":
    mode, *args = sys.argv[1:]
    paths = [Path(a).resolve() for a in args[:4]]
    if mode == "export":
        generate(*paths)
    elif mode == "audit":
        audit(*paths, *args[4:])
    else:
        raise SystemExit("export | audit")
