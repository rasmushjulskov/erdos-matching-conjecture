"""Read the independent source build's schedule and module receipts.

The source list is pinned independently of both schedules. No imports of the
other build's code. Preserve its object table even after its temporary library
becomes unavailable.
"""

from collections import defaultdict
from hashlib import sha256
import re
from proof import INDEX, FINAL, load, key, verify
from prepare import require, digest
from plan import LAST, table

CLEAN_PLAN = "5101c681ac07c005b2b7a30b5a3d09a9b4d1e616a828055e315fc770f3fb31ce"
TABLE = "26aa6f79f487b6462cd7b393e1f893bf11506ff72fbd97be424f953fb3e2ee94"
LEAN = "version 4.34.1, commit 5045d0056413266e57c625dcd7c365b10e377c52"
MATHLIB = "d13f23b723b8a846827a245b89c10fc7d3f11612"
PARTS = (".olean", ".olean.server", ".olean.private")
SUFFIXES = PARTS + (".ir",)
HEX = re.compile("[a-f0-9]{64}")


def inventory(base):
    src = base / "input/index.json"
    require(digest(src) == INDEX, "different old object inventory")
    return load(src)


class Build:
    def __init__(self, meta, manifest, index):
        plan = meta / "plan.json"
        modules = meta / "modules.tsv"
        require(
            digest(plan) == CLEAN_PLAN and digest(modules) == TABLE and digest(manifest) == FINAL,
            "wrong clean schedule or final source list",
        )
        data = load(plan)
        self.sources = table(manifest)
        self.jobs = [*data["core"], *data["shards"], data["join"]]
        require(
            data["root"] == LAST[-1]
            and data["theorem"] == verify.MATCHING
            and data["modules_sha256"] == TABLE
            and self.sources.keys() == index.keys()
            and len(self.jobs) == len(set(self.jobs)) == 20,
            "bad clean plan",
        )
        require(
            {m for m, x in index.items() if x["source"] != self.sources[m]} == set(LAST),
            "unexpected source delta",
        )
        self.modules = defaultdict(set)
        self.below = {}
        self.jobof = {}
        names = []
        for line in modules.read_text().splitlines():
            n, h, _, _, _, j, dep = line.split("\t")
            require(n not in self.below and self.sources[n] == h, "duplicate or changed module")
            parents = [names[int(v)] for v in dep.split(",")] if dep else []
            require(set(parents) == set(index[n]["imports"]), "different direct imports of " + n)
            names.append(n)
            self.below[n] = parents
            self.modules[j].add(n)
            self.jobof[n] = j
        require(
            self.below.keys() == index.keys() and set(self.jobs) == self.modules.keys(),
            "missing modules or jobs",
        )
        require(self.closure([LAST[-1]]) == index.keys(), "not the project closure")
        self.ancestors = {j: self.closure(ms) - ms for j, ms in self.modules.items()}
        for i, j in enumerate(self.jobs):
            require(all(self.jobof[m] in self.jobs[:i] for m in self.ancestors[j]), "job cycle")

    def closure(self, groups):
        done = set()
        todo = list(groups)
        while todo:
            mod = todo.pop()
            if mod in done:
                continue
            done.add(mod)
            todo.extend(self.below[mod])
        return done

    def audit(self, job, receipt, previous):
        require(
            job in self.jobs
            and receipt["job"] == job
            and receipt["status"] == "PASS"
            and receipt["plan"] == CLEAN_PLAN
            and receipt["tools"] == dict(lean=LEAN, mathlib=MATHLIB),
            "wrong build, version or job status",
        )
        rows = receipt["modules"]
        require(
            rows.keys() == self.modules[job] and receipt["used"].keys() == self.ancestors[job],
            "job coverage " + job,
        )
        for name, inputs in receipt["used"].items():
            require(
                name in previous and inputs == previous[name], "wrong object predecessor " + name
            )
        objects = {}
        for m, v in rows.items():
            fs = v["objects"]
            require(
                v["source"] == self.sources[m]
                and ".olean" in fs
                and fs.keys() <= set(SUFFIXES)
                and all(HEX.fullmatch(h) for h in fs.values()),
                "bad object list " + m,
            )
            require(
                [s for s in PARTS if s in fs] == list(PARTS[: sum(s in fs for s in PARTS)]),
                "incomplete object group " + m,
            )
            objects[m] = fs
        return objects


def actual(root, m, fs):
    """Compare every byte identified by a clean receipt, including any IR."""
    target = root.joinpath(*m.split("."))
    present = {
        ext: target.with_suffix(ext) for ext in SUFFIXES if target.with_suffix(ext).is_file()
    }
    require(present.keys() == fs.keys(), "different file list of " + m)
    for ext, path in present.items():
        require(digest(path) == fs[ext], "changed clean bytes of " + m + ext)
    return [str(present[s]) for s in PARTS if s in present]


def compare_basis(old, new):
    """Lean kernel declarations live in the public, server and private parts."""
    return all(old.get(s) == new.get(s) for s in PARTS)


def summary_hashes(job, receipt, report, index):
    """Bind the equality test to the exact two declaration containers."""
    old = {m: index[m]["files"] for m in receipt["modules"]}
    new = {m: v["objects"] for m, v in receipt["modules"].items()}
    changed = {m for m in old if not compare_basis(old[m], new[m])}
    require(changed == report.keys(), "incomplete comparison of " + job)
    for m, counts in report.items():
        require(
            len(counts) == sum(s in old[m] for s in PARTS) == sum(s in new[m] for s in PARTS)
            and all(type(n) is int and n >= 0 for n in counts),
            "declaration group count " + m,
        )
    return dict(
        job=job,
        clean=key(receipt),
        old=key(old),
        new=key(new),
        modules=len(old),
        identical=len(old) - len(changed),
        compared=len(changed),
        reports=key(report),
    )


def plan_name_digest(names):
    return sha256("".join(f"{names[n]}  {n}\n" for n in sorted(names)).encode()).hexdigest()
