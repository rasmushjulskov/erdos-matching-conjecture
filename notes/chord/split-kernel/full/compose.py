"""Reconstruct the theorem DAG from scratch, starting from trusted local kernel receipts.

A transferred receipt set must be pinned explicitly outside the transfer.
A digest authenticates bytes given such a pin. No digest proves a kernel ran.
"""

from collections import defaultdict, Counter
import argparse
import fcntl
import heapq
from pathlib import Path
import tempfile
import time

from budget import Turn
import verify
from prepare import require, digest, AXIOMS
from proof import load, store, key, official, INDEX, PINS, FINAL
from ledger import Ledger
from plan import PLAN, SCOPE, ordered
from audit import restore, inspect
from peer import local_stamp, page_stamp, worker_roles, check_role


def topological(graph, labels=None):
    """Dependency first. An edge follows even a single import or required repeat."""
    todo = []
    counts = {}
    edges = defaultdict(list)
    for k, deps in graph.items():
        require(deps <= graph.keys(), "missing predecessor")
        counts[k] = len(deps)
        if not deps:
            heapq.heappush(todo, k)
        for earlier in deps:
            edges[earlier].append(k)
    sequence = []
    while todo:
        n = heapq.heappop(todo)
        sequence.append(n)
        for other in edges[n]:
            counts[other] -= 1
            if not counts[other]:
                heapq.heappush(todo, other)
    missing = {n for n, c in counts.items() if c}
    if missing:
        start = min(missing)
        seen = {}
        chain = []
        while start not in seen:
            seen[start] = len(chain)
            chain.append(start)
            start = min(graph[start] & missing)
        cycle = chain[seen[start] :] + [start]
        if labels is not None:
            cycle = [labels[i] for i in cycle]
        raise ValueError(f"piece cycle {cycle}")
    return sequence


class Graph:
    def __init__(self, path):
        self.ledger = Ledger(path)
        self.graph = {}
        self.labels = []
        self.unresolved = {}
        self.repeated = 0
        self.imports = 0
        self.owner_count = 0

    def begin(self, ref):
        self.ref = ref
        self.owners = {}
        self.uses = defaultdict(set)
        self.checked = set()

    def visit(self, rec):
        i = len(self.labels)
        self.labels.append(rec["page"] + "/" + rec["piece"])
        self.graph[i] = set()
        for name, kind, sig, body, role in rec["entries"]:
            n = tuple(name)
            if role == "own":
                require(n not in self.owners, "two owners for " + str(n))
                self.owners[n] = i
            if role in ("use", "repeat"):
                self.uses[n].add(i)
            if role == "repeat":
                self.repeated += 1
            if role == "use":
                self.imports += 1
            self.checked.add(n)

    def end(self):
        ref = self.ref
        prior, owner = self.ledger.earlier(self.checked)
        require(not self.owners.keys() & prior.keys(), "a theorem has two owners across pages")
        self.owner_count += len(self.owners)
        owner.update(self.owners)
        add = {}
        for n in self.checked:
            item = ref[n]
            dep = self.uses.get(n, set())
            conditional = item[0] == "axiom" and n not in verify.ALLOWED
            need = item[0] == "thm" or conditional
            if n in prior:
                if conditional:
                    require(prior[n][:2] == ("thm", item[1]), "altered imported type or universe")
                else:
                    require(prior[n] == item, "changed repeated declaration " + str(n))
            elif not need or n in owner:
                add[n] = item
            if not need:
                require(n not in self.unresolved, "real declaration used as theorem")
                continue
            if n in self.unresolved:
                expected_sig, expected_body, waiting = self.unresolved.pop(n)
                require(expected_sig == item[1], "forward signature mismatch")
                if not conditional and expected_body is not None:
                    require(expected_body == item[2], "forward body mismatch")
                dep.update(waiting)
            else:
                expected_body = None
            if n in owner:
                for consumer in dep:
                    self.graph[consumer].add(owner[n])
            else:
                require(dep, "nonowned full proof")
                self.unresolved[n] = (item[1], expected_body if conditional else item[2], dep)
        self.ledger.add(add, set(), self.owners)
        self.owners.clear()
        self.checked.clear()
        self.uses.clear()

    def finish(self, complete):
        ordering = topological(self.graph, self.labels)
        ledger = self.ledger
        kinds, axs = ledger.stats()
        require(kinds.get("thm", 0) == self.owner_count, "bad theorem count")
        require(set(axs) <= verify.ALLOWED, "real axiom outside Init")
        result = dict(
            owners=self.owner_count,
            pieces=len(self.labels),
            kinds=kinds,
            axioms=sorted(map(verify.dotted, axs)),
            missing=len(self.unresolved),
            rechecks=self.repeated,
            imports=self.imports,
            edges=sum(map(len, self.graph.values())),
            declarations=sum(kinds.values()),
            **ledger.names(),
        )
        if complete:
            require(not self.unresolved, "missing theorem proofs")
            require(result["axioms"] == sorted(AXIOMS), "unexpected final axioms")
            result["signature"] = verify.check_matching_scope(ledger, result)
            result["inventory"] = ledger.inventory()
        return result, [self.labels[i] for i in ordering]


def used_modules(spec, index):
    """The upper overlays contribute their local declarations without importing children."""
    done = set()
    todo = spec["modules"].copy()
    while todo:
        n = todo.pop()
        if n in done:
            continue
        done.add(n)
        todo.extend(index[n]["imports"])
    require(not set(spec.get("overlay", ())) & done, "duplicated overlay")
    return sorted(done | set(spec.get("overlay", ())))


def verify_sources(folder, meta, spec, index, approved):
    data = load(folder / "input.json.gz")
    names = used_modules(spec, index)
    require(names == data["used"] == meta["used"], "different project modules for " + spec["tag"])
    require(
        data["spec"] == key(spec) and data["plan"] == PLAN and data["sha"] == meta["raw"],
        "unrelated export",
    )
    require(data["modules"] == key({m: index[m]["files"] for m in names}), "wrong input objects")
    require(data["binary"] in approved, "unapproved exporter")
    return names


def reconstruct(base, turn, temp, partial=False, selected=()):
    x = base / "input"
    plan = load(x / "plan.json.gz")
    require(
        key(plan) == PLAN and digest(x / "scope") == SCOPE and digest(x / "index.json") == INDEX,
        "source or plan",
    )
    index = load(x / "index.json")
    rows, _ = ordered(x)
    fixed = verify.read_instances(x / "instances.json", PINS["instances"])
    standard = official(x / "standard.ndjson", temp)
    local = local_stamp(x)
    roles = worker_roles(base, plan)
    workers = {}
    data = Graph(temp / "ledger.sqlite")
    processed = {}
    bound = set()
    counts = Counter()
    admitted = 0
    started = time.monotonic()
    try:
        for spec in plan["pages"]:
            tag = spec["tag"]
            if selected and tag not in selected:
                continue
            folder = base / "proof" / tag
            if not (folder / "sealed.json").exists():
                require(partial, "missing " + tag)
                continue
            if spec["kind"] == "final":
                from bind import final_view

                _, index = final_view(base, index, spec)
            turn.guard()
            ref, memo = restore(folder)
            stamp = page_stamp(base, folder, tag, local)
            if roles:
                check_role(base, folder, tag, roles[tag], stamp, local)
            workers[tag] = key(stamp)
            binaries = [stamp["kernel"]]
            bound.update(verify_sources(folder, memo, spec, index, {stamp["emit"]}))
            data.begin(ref)
            summary = inspect(
                folder, ref, memo, spec, rows, standard, fixed, binaries, data.visit, complete=True
            )
            data.end()
            summary.update(
                plan=PLAN,
                source=digest(folder / "input.json.gz"),
                reference=digest(folder / "reference.json.gz"),
                group=digest(folder / "group.json.gz"),
            )
            require(load(folder / "sealed.json") == summary, "page seal mismatch " + tag)
            processed[tag] = key(summary)
            counts[spec["kind"]] += 1
            admitted += summary["owners"]
            if len(processed) % 10 == 0 or len(processed) <= 3:
                print(
                    tag,
                    len(processed),
                    admitted,
                    "owners",
                    len(data.unresolved),
                    "unresolved names",
                    round(time.monotonic() - started, 1),
                    "s",
                    flush=True,
                )
        require(processed and set(selected) <= processed.keys(), "no such sealed selection")
        require(not selected or partial, "a selection is not complete")
        if not partial:
            require(
                len(processed) == len(plan["pages"]) and bound == index.keys(),
                "missing pages or module coverage",
            )
        result, order = data.finish(not partial)
        require(result["owners"] == admitted, "wrong total")
    finally:
        data.ledger.close()
    result.update(
        plan=PLAN,
        admitted=key(processed),
        workers=key(workers),
        modules=len(bound),
        pages=len(processed),
        groups=counts,
        ordered=key(order),
        target=verify.MATCHING,
    )
    if roles:
        result["worker_roles"] = key(roles)
    if not partial:
        from bind import validate_binding

        result["clean"] = validate_binding(base)
        result["sources"] = FINAL
        result["status"] = "COMPOSED"
        store(base / "order.json.gz", order)
        store(base / "pages.json.gz", processed)
        store(base / "composed.json", result)
    else:
        result["status"] = "PARTIAL ONLY"
        store(base / "partial.json", result)
    print(result, flush=True)
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("base", type=Path)
    parser.add_argument("--partial", action="store_true")
    parser.add_argument("--only", nargs="*", default=[])
    args = parser.parse_args()
    base = args.base.resolve()
    with (base / "driver.lock").open("a+") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        turn = Turn(base)
        turn.guard(full=True, reserve=950_000_000)
        with tempfile.TemporaryDirectory(dir=base, prefix="compose-") as path:
            reconstruct(base, turn, Path(path), args.partial, args.only)


if __name__ == "__main__":
    main()
