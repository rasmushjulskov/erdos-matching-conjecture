"""Read the assembly cache via local symlinks. No writes or links *in* the cache."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import sys
import zipfile

from meter import run

HERE = Path(__file__).resolve().parent
RECEIPT = "0532e7434a477ada338c473de4cb3c05d7f9afe57417c7665e57dfe9b136b0ae"
LIBRARY = "2b3110bec6fee5fba425c6d3d8106fbf1c1d97f721929f0843923207365e4fc7"
CLOSURE = "489ecd369052494534820555b9bd17c089bac376c4a4db6ecf8bcf8ce6354df6"
WRITER = "2e839d4ac1ef1992cfe09c489a97928ad8f8eaea3925bc76b511c6bf85e1b8aa"
QUOT = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"]
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
PILOTS = [(1069, "Word", "W4x5Far"), (274, "Strip", "S011398040"), (653, "Rect", "R7d8378de7")]
NS = "Erdos1020.Slice.SignWitness.Replay."
OUT = (".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig")


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def digest(p):
    h = sha256()
    with p.open("rb") as f:
        for buf in iter(lambda: f.read(1 << 20), b""):
            h.update(buf)
    return h.hexdigest()


def write(path, data):
    path.write_text(json.dumps(data, sort_keys=True, indent=2) + "\n")


def bank(a, pilots, closure):
    ledger = {
        int(x): (h, ix, archive)
        for x, h, ix, archive in (
            s.split() for s in (a / "bank/ledger.tsv").read_text().splitlines()
        )
    }
    result = []
    for slot, kind, section in pilots:
        key, ix, archive = ledger[slot]
        path = a / "bank/archives" / (archive + ".zip")
        name = f"SignWitness{kind}{section}Conclusion"
        module = "Erdos1020General." + name
        with zipfile.ZipFile(path) as z:
            index = z.read(key + ".txt")
            if kind == "Rect":
                obj = json.loads(index)
                indexed = obj.get("rectangle", obj)["index"][name] == closure[module]
            else:
                indexed = f"{closure[module]}  {name}.lean".encode() in index.splitlines()
            require(sha256(index).hexdigest() == ix and indexed, f"slot {slot} index")
            source = z.read(name + ".lean")
            require(
                sha256(source).hexdigest() == closure[module]
                and f"namespace {NS}{section}\n".encode() in source,
                f"slot {slot} source",
            )
        result.append(
            dict(
                slot=slot,
                digest=key,
                archive=archive,
                index=ix,
                module=module,
                root=NS + section + ".sign",
                source=closure[module],
            )
        )
    return result


def view(a, work):
    receipt = a / "runs/20261223-052204-low65.json"
    table = receipt.with_suffix(".closure")
    require(digest(receipt) == RECEIPT, "assembly run record pin")
    data = json.loads(receipt.read_bytes())
    # Assembly can keep several builds of a module. Use the same origin as the
    # run receipt, then check every available independent object digest.
    origins = {
        m: ("store-recorded" if label.startswith("NOT replayed") else "store-server")
        for label, group in data["served"].items()
        for m in group
    }
    imports = a / "library/imports.sha256"
    require(digest(imports) == LIBRARY, "library digests")
    pinned = {m: h for h, m in (s.split() for s in imports.read_text().splitlines())}
    require(digest(table) == data["closure"] == CLOSURE and not data["outstanding"], "closure pin")
    closure = {m: h for h, m in (s.split() for s in table.read_text().splitlines())}
    require(len(closure) == data["modules"] == 11179, "module list")
    pilots = bank(a, PILOTS, closure)
    require(
        set(p["slot"] for p in pilots) <= {s for leaf in data["leaves"] for s in leaf},
        "pilot usage",
    )
    write(work / "slots.json", pilots)
    lib = work / "lib"
    lib.mkdir(exist_ok=True)
    index = {}
    for label in ("store", "store-server", "store-recorded"):
        for p in sorted((a / label).glob("??/*/seal.json")):
            s = json.loads(p.read_bytes())
            name = s["module"]
            if name not in closure or label != origins.get(name, "store"):
                continue
            if name in pinned and s["files"][".olean"] != pinned[name]:
                continue
            require(
                s["token"] == p.parent.name
                and ".olean" in s["files"]
                and set(s["files"]) <= set(OUT),
                f"bad seal {p}",
            )
            if name in index:
                old = index[name]
                if old["files"] != s["files"]:
                    old.setdefault("ambiguous", []).append(s["token"])
                continue
            index[name] = dict(
                files=s["files"],
                store=label,
                token=s["token"],
                source=closure[name],
                independently_pinned=name in pinned,
            )
            for ext in s["files"]:
                dst = lib.joinpath(*name.split(".")).with_suffix(ext)
                dst.parent.mkdir(exist_ok=True, parents=True)
                src = p.parent / ("object" + ext)
                if dst.is_symlink():
                    require(dst.resolve() == src, f"stale symlink {dst}")
                else:
                    dst.symlink_to(src)
    print(
        len(index),
        "modules indexed, ambiguous:",
        [m for m, e in index.items() if "ambiguous" in e][:12],
        flush=True,
    )
    write(work / "index.json", index)
    return pilots, index


def check_inputs(work, log, index):
    used = sorted(line[6:] for line in log.read_text().splitlines() if line.startswith("local "))
    require(used and set(used) <= index.keys(), "unknown imports")
    ambiguous = [m for m in used if "ambiguous" in index[m]]
    require(not ambiguous, f"ambiguous imported modules: {ambiguous[:20]}")
    for m in used:
        e = index[m]
        for ext, h in e["files"].items():
            file = (work / "lib").joinpath(*m.split(".")).with_suffix(ext)
            require(digest(file) == h, f"object changed {m}")
    return used


def lean_env(work):
    lean = Path(os.environ["LEAN_BIN"]).resolve()
    limit = int(os.environ.get("LEAN_MEM_MB", "12000" if sys.platform == "darwin" else "6000"))
    require(0 < limit <= 12000, "per-process limit")
    env = dict(
        os.environ,
        LEAN_MEM_MB=str(limit),
        LEAN_NUM_THREADS="1",
        LEAN_JOBS="1",
        LEAN_SYSROOT=str(lean.parent.parent),
        PATH=str(lean.parent) + ":" + os.environ["PATH"],
        LEAN_PATH=f"{work}:{work}/lib:" + os.environ["MATHLIB_PATHS"],
    )
    return [lean, "-j1", f"-M{limit}", "-s131072"], env


def prepare(work, assembly):
    work.mkdir(parents=True, exist_ok=True)
    lean, env = lean_env(work)
    writer = Path(os.environ["EXPORT_SOURCE"]).resolve()
    require(digest(writer) == WRITER, "unrecognized exporter")
    (work / "LeanExport").mkdir(exist_ok=True)
    shutil.copyfile(writer, work / "LeanExport/Basic.lean")
    shutil.copyfile(HERE / "Fixture.lean", work / "Fixture.lean")
    for p in ["LeanExport/Basic", "Fixture"]:
        stats = run(
            [*lean, "-o", p + ".olean", p + ".lean"], work / (p + ".log"), cwd=work, env=env
        )
        print(p, stats, flush=True)

    def export(label, modules, roots, index=None):
        target = work / (label + ".ndjson")
        log = work / (label + ".log")
        with target.open("wb") as f:
            stats = run(
                [*lean, "--run", HERE / "Export.lean", *modules, "--", *QUOT, *roots],
                log,
                out=f,
                cwd=work,
                env=env,
            )
        print(label, target.stat().st_size, stats, flush=True)
        desc = dict(
            roots=roots,
            modules=modules,
            sha256=digest(target),
            size=target.stat().st_size,
            writer=WRITER,
            cost=stats,
        )
        if index is not None:
            used = check_inputs(work, log, index)
            write(work / (label + ".used.json"), {name: index[name] for name in used})
            desc.update(
                closure=CLOSURE,
                used=used,
                receipt=RECEIPT,
                library=LIBRARY,
                objects=digest(work / (label + ".used.json")),
            )
            require(set(modules) <= set(desc["used"]), "missing test imports")
        write(target.with_suffix(".json"), desc)

    export("standard", ["Init"], AXIOMS)
    export("toy", ["Fixture"], ["SplitExample.join"])
    if assembly:
        pilots, index = view(assembly, work)
        export("pilots", [x["module"] for x in pilots], [x["root"] for x in pilots], index)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("work", type=Path)
    p.add_argument("assembly", type=Path, nargs="?")
    a = p.parse_args()
    prepare(a.work.resolve(), a.assembly.resolve() if a.assembly else None)
