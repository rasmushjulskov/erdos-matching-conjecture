"""Shared reading and checking for the split build of the full proof. Standard library only."""
from __future__ import annotations

from dataclasses import dataclass
from hashlib import file_digest, sha256
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[2]
META = ROOT / "meta/full"
LOCAL = ("EMC", "Erdos1020General")
AXIOMS = ("propext", "Classical.choice", "Quot.sound")
NAME = re.compile(r"(?:EMC|Erdos1020General)(?:\.[A-Za-z0-9_]+)*")
HEX = re.compile(r"[0-9a-f]{64}")
IMPORT = re.compile(r"\s*(?:(?:public|private|meta)\s+)*import(?:\s+all)?\s+([A-Za-z0-9_.«»]+)\s*(?:--.*)?")
SUFFIXES = (".olean", ".olean.server", ".olean.private", ".ir")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def filehash(path):
    with Path(path).open("rb") as f:
        return file_digest(f, "sha256").hexdigest()


def digest(data):
    return sha256(data).hexdigest()


def source_path(module):
    require(NAME.fullmatch(module), f"invalid module name {module!r}")
    return Path(*module.split(".")).with_suffix(".lean")


def local_imports(text):
    """Project imports in the header. The build compares them with Lean's own header parser."""
    found = []
    text = re.sub(r"\A(?:\s|/-.*?-/|--[^\n]*\n)*", "", text, flags=re.S)
    for line in text.splitlines():
        if not line.strip() or line.strip() in ("module", "prelude") or line.lstrip().startswith("--"):
            continue
        match = IMPORT.fullmatch(line)
        if not match:
            break
        if match[1].split(".")[0] in LOCAL:
            found.append(match[1])
    return tuple(dict.fromkeys(found))


@dataclass(frozen=True)
class Module:
    name: str
    sha256: str
    bytes: int
    cost: int       # estimated CPU seconds for build and replay. It only balances the jobs.
    place: str      # "git" or the job whose archive holds the source
    job: str
    deps: tuple


def render(modules):
    index = {m.name: str(i) for i, m in enumerate(modules)}
    return "".join("\t".join((m.name, m.sha256, str(m.bytes), str(m.cost), m.place, m.job,
                              ",".join(index[d] for d in m.deps))) + "\n" for m in modules)


def parse(text):
    """Every import must be listed earlier, so the order is a valid build order and has no cycle."""
    names, result = [], []
    for row in text.splitlines():
        cells = row.split("\t")
        require(len(cells) == 7, f"malformed row {row[:80]!r}")
        name, sha, size, cost, place, job, deps = cells
        require(NAME.fullmatch(name) and HEX.fullmatch(sha), f"malformed row {row[:80]!r}")
        positions = [int(d) for d in deps.split(",")] if deps else []
        require(all(0 <= d < len(names) for d in positions), f"{name} imports a later module")
        result.append(Module(name, sha, int(size), int(cost), place, job, tuple(names[d] for d in positions)))
        names.append(name)
    require(len(set(names)) == len(names), "a module is listed twice")
    require(render(result) == text, "module list is not in its normal form")
    return result


@dataclass(frozen=True)
class Plan:
    root: str
    theorem: str
    core: tuple         # jobs that run one after the other
    shards: tuple       # jobs that run in parallel and need only the core
    join: str
    archives: dict      # job -> {file, bytes, sha256}
    modules: tuple

    def of(self, job):
        return [m for m in self.modules if m.job == job]


def closure(modules, names):
    table, seen, todo = {m.name: m for m in modules}, set(), list(names)
    while todo:
        n = todo.pop()
        if n not in seen:
            seen.add(n)
            todo += table[n].deps
    return seen


def validate(plan):
    """The jobs cover the proof exactly once, and nothing needs an object from a job that has not run."""
    jobs = [*plan.core, *plan.shards, plan.join]
    require(len(set(jobs)) == len(jobs) and all(re.fullmatch(r"[a-z]+(-\d+)?", j) for j in jobs), "invalid job names")
    require({m.job for m in plan.modules} == set(jobs), "jobs and modules differ")
    require(1 <= len(plan.shards) <= 256, "GitHub allows 1 to 256 jobs in a matrix")
    require({m.name for m in plan.modules} == closure(plan.modules, [plan.root]), "a module is outside the proof")
    table, stage = {m.name: m for m in plan.modules}, {j: i for i, j in enumerate(plan.core)}
    for m in plan.modules:
        for d in m.deps:
            here, there = m.job, table[d].job
            fine = here == there or (stage.get(there, 10**6) < stage.get(here, 10**5)) or here == plan.join
            require(fine, f"{m.name} in {here} needs {d} from {there}")
        require(m.place in ("git", m.job), f"{m.name} has its source in another job's archive")
    require(set(plan.archives) == {m.place for m in plan.modules} - {"git"}, "archives and modules differ")
    return plan


def load(folder=META):
    meta = json.loads((folder / "plan.json").read_text())
    raw = (folder / "modules.tsv").read_bytes()
    require(digest(raw) == meta["modules_sha256"], "modules.tsv differs from plan.json")
    return validate(Plan(meta["root"], meta["theorem"], tuple(meta["core"]), tuple(meta["shards"]), meta["join"],
                         meta["archives"], tuple(parse(raw.decode()))))
