#!/usr/bin/env python3
"""Maintainers only: divide a finished proof into the Git part, the job archives and the plan.

  make.py --root MODULE --theorem NAME --pool FOLDER [--pool FOLDER ...] --archives DIR [--costs FILE] [--closure FILE]

A pool holds Lean sources, plain or as .lean.xz, in any folders. Two different
sources for one module are an error. `--closure` is the assembly's list of
`sha256  module`. With it the result must be exactly that list. Nothing here
proves anything. The jobs compile and replay whatever this writes.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
import io
import json
import lzma
import os
from pathlib import Path
import re
import sys
import tarfile

from common import LOCAL, META, ROOT, Module, Plan, digest, filehash, local_imports, render, require, source_path, validate
import sources
import split

sys.path.insert(0, str(ROOT / "scripts"))
import leak_scan  # noqa: E402

GIT_BYTES = 100_000     # larger sources are data and go to the archives


def index(pools):
    """Module -> paths. Files below EMC/ belong to EMC, all others to Erdos1020General."""
    found = {}
    for pool in pools:
        for p in sorted(pool.rglob("*.lean*")):
            stem = p.name.removesuffix(".xz").removesuffix(".lean")
            if p.is_file() and p.name in (stem + ".lean", stem + ".lean.xz"):
                space = "EMC" if p.parent.name == "EMC" else "Erdos1020General"
                found.setdefault(f"{space}.{stem}", []).append(p)
    return found


def read(source, name):
    """A source is its text, or the files that hold it. The whole proof is too large to keep in memory."""
    if isinstance(source, bytes):
        return source
    data = {lzma.decompress(p.read_bytes()) if p.suffix == ".xz" else p.read_bytes() for p in source}
    require(len(data) == 1, f"{len(data)} different sources for {name}")
    return data.pop()


def each(work, rows, workers):
    """Apply `work` to every row, in order."""
    if workers == 1:
        return [work(*r) for r in rows]
    with ProcessPoolExecutor(workers) as pool:
        return list(pool.map(work, *zip(*rows), chunksize=1))


def look(name, source):
    """Everything the plan needs to know about one source, after the lexical and the privacy scan."""
    data = read(source, name)
    text = data.decode("utf-8")
    deps = local_imports(text)
    require(all(d.split(".")[0] in LOCAL for d in deps), name)
    sources.scan(name, data)
    found = leak_scan.check_text(name, text)
    require(not found, f"private text: {found[:3]}")
    return dict(sha256=digest(data), bytes=len(data), deps=deps,
                mathlib=re.findall(r"^import (Mathlib\.\S+)", text, re.M))


def gather(found, root, workers=1):
    """The sources below `root`, and nothing else."""
    table, facts, todo = {}, {}, [root]
    while todo:
        for name in todo:
            require(name in found, f"no source for {name}")
        new = each(look, [(n, found[n]) for n in todo], workers)
        table.update({n: found[n] for n in todo})
        facts.update(zip(todo, new))
        todo = sorted({d for f in new for d in f["deps"]} - set(facts))
    return table, facts


def check_mathlib(facts):
    """install-lean.sh fetches the listed Mathlib modules. A direct import outside the list would be missing."""
    listed = set((ROOT / "meta/mathlib-modules.txt").read_text().split())
    used = {x for f in facts.values() for x in f["mathlib"]}
    require(used <= listed, f"add to meta/mathlib-modules.txt: {sorted(used - listed)}")


def pack(path, rows):
    """A reproducible tar.xz: sorted names, no times, no owners."""
    with lzma.open(path, "xb", preset=6) as out, tarfile.open(fileobj=out, mode="w|", format=tarfile.USTAR_FORMAT) as tar:
        for name, source in sorted(rows, key=lambda r: r[0]):
            data = read(source, name)
            info = tarfile.TarInfo(source_path(name).as_posix())
            info.size, info.mode = len(data), 0o644
            tar.addfile(info, io.BytesIO(data))
    require(path.stat().st_size < 2 * 1024**3, f"{path.name} exceeds the limit of a release asset")
    return dict(file=path.name, bytes=path.stat().st_size, sha256=filehash(path))


def make(table, facts, costs, root, theorem, archives, target, *, core_budget, part_budget, label, workers=1):
    check_mathlib(facts)
    deps, size = {n: f["deps"] for n, f in facts.items()}, {n: f["bytes"] for n, f in facts.items()}
    cost = {n: max(1, round(costs.get(n, 26 + size[n] / 27e3))) for n in table}
    seq, job = split.split(deps, cost, root, core_budget=core_budget, part_budget=part_budget)
    old = {n for n in seq if (ROOT / "src" / source_path(n)).is_file()}
    require(all(filehash(ROOT / "src" / source_path(n)) == facts[n]["sha256"] for n in old), "a published source changed")
    small = old | {n for n in seq if size[n] <= GIT_BYTES and not job[n].startswith("part")} | \
        {n for n in seq if size[n] <= GIT_BYTES and "SignWitness" not in n}
    require(not (target / "proof/src").exists(), "remove the previous proof/src first")
    for n in small - old:
        path = target / "proof/src" / source_path(n)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(read(table[n], n))
    archives.mkdir(parents=True)
    names = sorted({job[n] for n in seq if n not in small})
    packed = each(pack, [(archives / f"{label}-{j}.tar.xz", [(n, table[n]) for n in seq if job[n] == j and n not in small])
                         for j in names], workers)
    records = dict(zip(names, packed))
    modules = tuple(Module(n, facts[n]["sha256"], size[n], cost[n], "git" if n in small else job[n], job[n],
                           tuple(deps[n])) for n in seq)
    jobs = sorted(set(job.values()))
    plan = validate(Plan(root, theorem, tuple(sorted((j for j in jobs if j.startswith("core")),
                                                     key=lambda j: int(j[5:]))),
                         tuple(j for j in jobs if j.startswith("part")), "join", records, modules))
    text = render(modules)
    folder = target / "meta/full"
    folder.mkdir(parents=True, exist_ok=True)
    (folder / "modules.tsv").write_text(text)
    (folder / "plan.json").write_text(json.dumps(dict(
        root=root, theorem=theorem, core=plan.core, shards=plan.shards, join=plan.join, archives=records,
        modules_sha256=digest(text.encode())), indent=1) + "\n")
    return plan


def main():
    cli = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    cli.add_argument("--root", required=True)
    cli.add_argument("--theorem", required=True)
    cli.add_argument("--pool", type=Path, action="append", required=True)
    cli.add_argument("--archives", type=Path, required=True)
    cli.add_argument("--costs", type=Path, help="JSON: module -> CPU seconds of build and replay on a runner")
    cli.add_argument("--closure", type=Path)
    cli.add_argument("--target", type=Path, default=ROOT)
    cli.add_argument("--core-hours", type=float, default=14)
    cli.add_argument("--part-hours", type=float, default=4)
    cli.add_argument("--label", default="erdos-1020-proof")
    cli.add_argument("--workers", type=int, default=os.cpu_count())
    args = cli.parse_args()
    table, facts = gather(index(args.pool), args.root, args.workers)
    if args.closure:
        want = dict(reversed(r.split("  ")) for r in args.closure.read_text().splitlines())
        have = {n: f["sha256"] for n, f in facts.items()}
        require(want == have, f"the closure differs in {len(set(want.items()) ^ set(have.items()))} entries")
    plan = make(table, facts, json.loads(args.costs.read_text()) if args.costs else {}, args.root, args.theorem,
                args.archives, args.target, core_budget=args.core_hours * 3600, part_budget=args.part_hours * 3600,
                label=args.label, workers=args.workers)
    hours = {j: sum(m.cost for m in plan.of(j)) / 3600 for j in (*plan.core, *plan.shards, plan.join)}
    git = [m for m in plan.modules if m.place == "git"]
    print(f"{len(plan.modules)} modules, {len(git)} in Git ({sum(m.bytes for m in git) / 1e6:.0f} MB), "
          f"{len(plan.archives)} archives ({sum(a['bytes'] for a in plan.archives.values()) / 1e6:.0f} MB)")
    print(f"{len(plan.core)} core jobs, {len(plan.shards)} parts, about {sum(hours.values()):.0f} CPU hours, "
          f"largest job {max(hours.values()):.1f}")


if __name__ == "__main__":
    main()
