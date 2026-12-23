"""Bind the split proof to the independently compiled, final source tree.

This only reads the outside job directories. The two tiny closing objects are
retained here so the last two exports can use their final versions directly.
No other compiled project object is copied.
"""

import argparse
from collections import Counter
import fcntl
import json
from pathlib import Path
import tempfile

from budget import Turn
from proof import key, load, store, write_atomic, require, digest, INDEX, FINAL
from prepare import lean_env
from plan import PLAN, LAST
from clean import CLEAN_PLAN, TABLE, Build, actual, compare_basis, inventory, summary_hashes

PROGRAM = Path(__file__).with_name("Compare.lean")
READER = "bc558b15ae12e4f9b32d2f0cb839ff69d05403ea2b0273b07c6d4b0f228f2aa9"
BATCH = 600_000_000


def compare_group(turn, temp, work, requests):
    """Use one fresh Lean process per batch. Do not mix compacted regions."""
    require(digest(PROGRAM) == READER, "unrecognized comparison program")
    pairs = temp / "pairs"
    lines = [json.dumps([left, right]) for _, left, right, _ in requests]
    pairs.write_text("\n".join(lines) + "\n")
    lean, env = lean_env(work)
    with (temp / "answer").open("wb") as out:
        cost = turn.run(
            [*lean, "--run", PROGRAM, pairs], temp / "compare.log", cwd=work, env=env, out=out
        )
    reply = (temp / "answer").read_text().splitlines()
    result = {}
    for (m, left, right, imports), line in zip(requests, reply, strict=True):
        counts, below = json.loads(line)
        require(
            len(counts) == len(left) == len(right) and below == imports and m not in result,
            "unexpected header " + m,
        )
        result[m] = counts
    require(len(result) == len(requests) and digest(PROGRAM) == READER, "incomplete comparison")
    return result, cost


def against(base, turn, temp, index, job, receipt, root):
    """Check all clean object bytes. Check original bytes again when comparing terms."""
    work = base / "input"
    reports = {}
    costs = []
    batch = []
    size = 0

    def flush():
        nonlocal batch, size
        if not batch:
            return
        found, cost = compare_group(turn, temp, work, batch)
        for m, _, _, _ in batch:
            actual(work / "lib", m, {k: v for k, v in index[m]["files"].items() if k != ".ir.sig"})
            actual(root, m, receipt["modules"][m]["objects"])
        reports.update(found)
        costs.append(cost)
        batch, size = [], 0

    for m, entry in sorted(receipt["modules"].items()):
        turn.guard()
        files = entry["objects"]
        right = actual(root, m, files)
        old = index[m]["files"]
        if not compare_basis(old, files):
            left = actual(work / "lib", m, {k: v for k, v in old.items() if k != ".ir.sig"})
            charge = sum(Path(p).stat().st_size for p in left + right)
            if batch and size + charge > BATCH:
                flush()
            size += charge
            batch.append((m, left, right, index[m]["imports"]))
        if m in LAST:
            for ext, h in files.items():
                target = (base / "binding/top").joinpath(*m.split(".")).with_suffix(ext)
                file = root.joinpath(*m.split(".")).with_suffix(ext)
                require(file.stat().st_size < 20_000_000, "oversized closing file")
                write_atomic(target, file.read_bytes())
                require(digest(target) == h, "wrong retained closing bytes")
    flush()
    summary = summary_hashes(job, receipt, reports, index)
    return dict(
        result=summary,
        receipt=receipt,
        records=reports,
        reader=READER,
        measure=costs,
        plan=PLAN,
        sources=FINAL,
        source_index=INDEX,
    )


def read_job(path, build, index, previous, job):
    record = load(path)
    require(
        record["reader"] == READER
        and record["plan"] == PLAN
        and record["sources"] == FINAL
        and record["source_index"] == INDEX,
        "job context",
    )
    receipt = record["receipt"]
    made = build.audit(job, receipt, previous)
    summary = summary_hashes(job, receipt, record["records"], index)
    require(record["result"] == summary, "job comparison changed")
    costs = record["measure"]
    require(
        bool(costs) == bool(record["records"])
        and all(
            c["exit"] == 0 and 0 < c["rss_mb"] <= 12000 and 0 <= c["footprint_mb"] <= 12000
            for c in costs
        ),
        "missing or failed declaration check",
    )
    require(not made.keys() & previous.keys(), "two jobs for one object")
    previous.update(made)
    return summary


def build_inputs(base, index):
    folder = base / "binding"
    return Build(folder, folder / "expected.closure", index)


def collect(base, index, *, full):
    root = base / "binding"
    build = build_inputs(base, index)
    sealed = {}
    totals = Counter()
    previous = {}
    for job in build.jobs:
        path = root / "jobs" / (job + ".json.gz")
        if not path.exists():
            require(not full, "missing clean job " + job)
            continue
        summary = read_job(path, build, index, previous, job)
        sealed[job] = digest(path)
        for k in ("identical", "compared", "modules"):
            totals[k] += summary[k]
    require(
        totals["modules"] == len(previous) == totals["identical"] + totals["compared"],
        "bad comparison counts",
    )
    if full:
        require(
            previous.keys() == index.keys() and len(sealed) == len(build.jobs), "incomplete binding"
        )
        for m in LAST:
            actual(root / "top", m, previous[m])
    return dict(
        plan=PLAN,
        old=INDEX,
        clean=CLEAN_PLAN,
        sources=FINAL,
        table=TABLE,
        reader=READER,
        jobs=sealed,
        objects=key(previous),
        totals=dict(totals),
    ), previous


def validate_binding(base):
    index = inventory(base)
    data, _ = collect(base, index, full=True)
    require(load(base / "binding/complete.json") == data, "clean binding seal mismatch")
    return key(data)


def link(path, source):
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.is_symlink():
        require(path.resolve() == source.resolve(), "changed input view")
    else:
        require(not path.exists() and source.is_file(), "missing or foreign input")
        path.symlink_to(source.resolve())


def make_view(base, index, previous):
    """The clean top is read as declarations. All shared inputs have been compared."""
    root = base / "binding"
    work = root / "view"
    for name in ["emit", "scope"]:
        link(work / name, base / "input" / name)
    for m, v in index.items():
        name = Path(*m.split("."))
        src, fs = (root / "top", previous[m]) if m in LAST else (base / "input/lib", v["files"])
        for ext in fs:
            link((work / "lib" / name).with_suffix(ext), (src / name).with_suffix(ext))


def final_view(base, index, spec):
    require(
        spec["kind"] == "final" and spec["tag"] in ("closing", "theorem"), "unexpected final page"
    )
    orig = inventory(base)
    data, previous = collect(base, orig, full=True)
    require(load(base / "binding/complete.json") == data, "invalid final object evidence")
    current = orig.copy()
    sources = table_sources(base)
    for m in LAST:
        current[m] = dict(orig[m], files=previous[m], source=sources[m])
    require(index == orig or index == current, "foreign original view")
    work = base / "binding/view"
    for m in LAST:
        actual(work / "lib", m, previous[m])
    require(
        digest(work / "scope") == digest(base / "input/scope")
        and digest(work / "emit") == digest(base / "input/emit"),
        "changed final writer",
    )
    return work, current


def table_sources(base):
    from plan import table

    return table(base / "binding/expected.closure")


def plan_inputs(base, meta, manifest):
    index = inventory(base)
    build = Build(meta, manifest, index)
    root = base / "binding"
    for src, h in [
        (meta / "modules.tsv", TABLE),
        (meta / "plan.json", CLEAN_PLAN),
        (manifest, FINAL),
    ]:
        path = root / ("expected.closure" if h == FINAL else src.name)
        if not path.exists():
            write_atomic(path, src.read_bytes())
        require(digest(path) == h, "different job schedule")
    return build, index


def bind(base, turn, meta, manifest, objects, complete):
    build, index = plan_inputs(base, meta, manifest)
    root = base / "binding"
    _, done = collect(base, index, full=False)
    available = {}
    for folder in objects:
        for path in sorted(folder.glob("*/receipt.json")):
            data = load(path)
            j = data["job"]
            require(j in build.jobs and j not in available, "unknown or duplicate job " + j)
            available[j] = path
    print(
        len(index),
        "sources",
        len(done),
        "previously bound",
        len(available),
        "jobs available",
        flush=True,
    )
    for j in build.jobs:
        if j not in available:
            continue
        path = root / "jobs" / (j + ".json.gz")
        incoming = available[j]
        receipt = load(incoming)
        if path.exists():
            require(load(path)["receipt"] == receipt, "clean job changed " + j)
            continue
        if not turn.ready(40):
            break
        if not build.ancestors[j] <= done.keys():
            print("waiting for predecessors", j, flush=True)
            continue
        build.audit(j, receipt, done)
        with tempfile.TemporaryDirectory(dir=root, prefix="compare-") as name:
            data = against(base, turn, Path(name), index, j, receipt, incoming.parent / "lib")
        require(load(incoming) == receipt, "job changed while binding " + j)
        store(path, data)
        result = read_job(path, build, index, done, j)
        print(
            "bound",
            j,
            result["identical"],
            "byte-identical",
            result["compared"],
            "compared",
            len(done),
            "of",
            len(index),
            flush=True,
        )
    if complete:
        data, previous = collect(base, index, full=True)
        make_view(base, index, previous)
        store(root / "complete.json", data)
        print("Clean binding", validate_binding(base), data["totals"], flush=True)
    else:
        print("Partial binding, no final credit", len(done), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path)
    parser.add_argument("--meta", type=Path, required=True)
    parser.add_argument("--manifest", type=Path, required=True)
    parser.add_argument("--objects", type=Path, nargs="*", default=[])
    parser.add_argument("--complete", action="store_true")
    args = parser.parse_args()
    base = args.base.resolve()
    # This turn can replace any one of the local proof workers in the slot
    # pool. The comparison writes only under binding/ and publishes a complete
    # seal last. Nonfinal proof turns cannot read that seal. In particular we
    # need no lock in the independent build or on another worker's receipts.
    with (base / "binding.lock").open("a+") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        bind(
            base,
            Turn(base, 535),
            args.meta.resolve(),
            args.manifest.resolve(),
            [f.resolve() for f in args.objects],
            args.complete,
        )


if __name__ == "__main__":
    main()
