"""Reproduce the three actual sign checks with one shared library."""

import json
from pathlib import Path
import sys

from prepare import CLOSURE, NS, PILOTS, digest, require, write
from meter import run
import verify


def projections(
    work, directory, sha, label="pilots", targets=PILOTS, owned=frozenset(), fixed=frozenset()
):
    path = work / (label + ".ndjson")
    d = json.loads(path.with_suffix(".json").read_text())
    roots = [NS + s + ".sign" for _, _, s in targets]
    require(
        d["closure"] == CLOSURE and d["roots"] == roots and d["sha256"] == sha == digest(path),
        "wrong reference",
    )
    if label == "pilots":
        require(d["objects"] == digest(work / "pilots.used.json"), "wrong inventory")
    directory.mkdir(parents=True)
    ref, scan = verify.read_catalog(path, directory, "input", sha)
    thms = [key for key, entry in ref.items() if entry[0] == "thm"]
    # Untrusted scheduling heuristic. Instance definitions remain definitions.
    # Each leaf is identified by its exact Lean namespace and module prefix.
    groups = [[] for _ in range(1 + len(roots))]
    for j, key in enumerate(thms):
        if key in owned:
            continue
        name = verify.dotted(key)
        group = 0
        for n, (_, k, s) in enumerate(targets, 1):
            if NS + s + "." in name or "SignWitness" + k + s in name:
                require(group == 0, "non-disjoint pilot addresses")
                group = n
        groups[group].append(j)
    require(all(groups[1:]), "unmatched pilot")
    if not groups[0]:
        groups = groups[1:]
    for i, group in enumerate(groups):
        print(
            "plan", i, len(group), group[0], group[-1], verify.dotted(thms[group[-1]]), flush=True
        )
    plan = directory / "plan.json"
    write(plan, groups)
    copies = directory / "always-full.json"
    write(copies, [i for i, n in enumerate(thms) if n in fixed])
    parts = directory / "exports"
    cost = run(
        [verify.reader().with_name("project"), path, plan, parts, copies],
        directory / "projection.log",
    )
    write(directory / "cost.json", dict(plan_read=scan, projection=cost))
    files = sorted(parts.glob("part-*.ndjson"))
    require(len(files) == len(groups), "missing part")
    return roots, files


def main(work, directory, sha, instance_file, instance_pin):
    fixed = verify.read_instances(instance_file, instance_pin)
    roots, files = projections(work, directory, sha, fixed=fixed)
    result = verify.verify(
        work / "standard.ndjson",
        work / "pilots.ndjson",
        sha,
        roots,
        files,
        directory / "audit",
        fixed=fixed,
    )
    require(list(result["root_owners"].values()) == [1, 2, 3], "wrong pilot owners")


if __name__ == "__main__":
    main(
        Path(sys.argv[1]).resolve(),
        Path(sys.argv[2]).resolve(),
        sys.argv[3],
        Path(sys.argv[4]),
        sys.argv[5],
    )
