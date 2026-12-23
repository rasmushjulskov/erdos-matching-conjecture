"""Plan proof coverage by walking the real Lean declarations without exporting their terms.

This is an inventory only. It never writes to the checker's owner ledger.
"""

from collections import Counter
import json
from pathlib import Path
import re
import sqlite3
import sys
import time

from prepare import CLOSURE, HERE, NS, QUOT, check_inputs, digest, lean_env, require, write
from bounded import DISPATCH
from meter import run
from ledger import encode, name_inventory
from verify import ALLOWED, dotted

TARGET = DISPATCH + "StampTheorem.erdos_1020"
# LeanExport also includes dependencies implicit in literals. These three
# primitives occur in the applied signs and are checked against the stock sample.
BUILTINS = {tuple(n.split(".")) for n in [*QUOT, "Nat", "String.ofList", "Char.ofNat"]}


def load(path):
    return json.loads(path.read_bytes())


def execute(work, index, directory, label, modules, overlay, roots, cuts, providers=frozenset()):
    lean, env = lean_env(work)
    d = directory / label
    d.mkdir()
    provided = {m for _, m in providers}
    for name, items in [("modules", modules), ("extra", overlay), ("providers", provided)]:
        (d / name).write_text("".join(m + "\n" for m in sorted(items)))
    for name, items in [("roots", roots), ("cuts", cuts), ("delegated", {n for n, _ in providers})]:
        (d / name).write_text("".join(n + "\n" for n in sorted(map(encode, items))))
    output = d / "names.jsonl"
    log = d / "run.log"
    with output.open("wb") as stream:
        costs = run(
            [
                *lean,
                "--run",
                HERE / "Reach.lean",
                "modules",
                "extra",
                "roots",
                "cuts",
                "providers",
                "delegated",
            ],
            log,
            out=stream,
            cwd=d,
            env=env,
        )
    require("panic" not in log.read_text().lower(), "inventory panic")
    used = check_inputs(work, log, index)
    require((set(modules) | set(overlay) | provided) <= set(used), "missing inventory modules")
    data = {}
    external, boundary = set(), set()
    helpers, verified = set(), set()
    with output.open() as stream:
        for line in stream:
            kind, key, *detail = json.loads(line)
            name = tuple(key)
            if kind in ("helper", "verified"):
                require(len(detail) == 1 and detail[0] in used, "missing helper source")
                (helpers if kind == "helper" else verified).add((name, detail[0]))
                continue
            require(not detail, "unexpected payload")
            if kind == "boundary":
                boundary.add(name)
            elif kind == "external":
                external.add(name)
            else:
                require(name not in data, "duplicate inventory name")
                data[name] = kind
    require(boundary == cuts, "some chosen signs are unreachable")
    require(verified == providers, "unchecked shared theorem provider")
    require(roots <= data.keys(), "incomplete traversal")
    summary = dict(
        modules=len(set(used) - provided),
        providers=len(verified),
        unused_duplicates=sum(
            s.startswith("unselected duplicate ") for s in log.read_text().splitlines()
        ),
        kinds=dict(Counter(data.values())),
        dependencies=len(external),
        cuts=len(cuts),
        cost=costs,
        output=digest(output),
    )
    write(d / "walk.json", summary)
    print(label, summary, flush=True)
    return data, external, summary, set(used) - provided, helpers


def test(work, dest, index, check, stock):
    # Compare every name and declaration kind on the 12-root real sample.
    ref = load(check / "audit/report.json")
    comparison = load(stock / "comparison.json")
    require(
        ref["inventory"] == comparison["inventory"] and not comparison["diff"], "changed sample"
    )
    targets = {tuple(n.split(".")) for n in ref["roots"]}
    imports = [
        n[6:] for n in (stock / "stock.log").read_text().splitlines() if n.startswith("local ")
    ]
    top = set(imports) - {p for m in imports for p in index[m]["imports"]}
    data, external, info, _, _ = execute(
        work, index, dest, "sample", top, [], targets | BUILTINS, set()
    )
    with (stock / "stock.catalog").open() as f:
        original = {tuple(k): kind for k, kind, _, _ in map(json.loads, f)}
    diff = [k for k in data.keys() | original.keys() if data.get(k) != original.get(k)]
    require(
        not diff and not external and len(original) == ref["declarations"],
        f"walk mismatch {len(diff)}, e.g. {diff[:5]}",
    )
    return dict(matched=len(original), inventory=ref["inventory"], traversal=info)


def plan(work, index, cap):
    overlay = set(load(work / "top.json")["overlay"])
    shape = re.compile(r"Erdos1020General\.SignWitness(?:Word|Strip|Rect)(.+)Conclusion")
    names = {
        m: tuple((NS + match[1] + ".sign").split("."))
        for m in index
        if (match := shape.fullmatch(m))
    }
    require(len(names) == len(set(names.values())) == 2704, "unexpected names")
    local = set()
    pieces = []
    pending = set()
    roots = set()
    size = 0
    for m, root in sorted(names.items()):
        prefix = m.removesuffix("Conclusion")
        found = set()
        stack = [m]
        while stack:
            name = stack.pop()
            if name in found:
                continue
            found.add(name)
            stack.extend(k for k in index[name]["imports"] if k.startswith(prefix))
        require(not local.intersection(found), "modules shared between leaves")
        local.update(found)
        size_here = sum(
            (work / "lib").joinpath(*n.split(".")).with_suffix(".olean").stat().st_size
            for n in found
        )
        if size and size_here + size > cap:
            pieces.append((pending, roots))
            pending, roots, size = set(), set(), 0
        pending.update(found)
        size += size_here
        roots.add(root)
    if pending:
        pieces.append((pending, roots))
    require(not local & overlay, "duplicate upper module")
    static = index.keys() - local - overlay
    parents = {p for m in static for p in index[m]["imports"]}
    require(parents <= static, f"base depends on generated inputs: {sorted(parents - static)[:5]}")
    return pieces, static - parents, overlay, set(names.values())


def measure(work, dest, check, stock):
    start_time, cpu = time.monotonic(), time.process_time()
    dest.mkdir(parents=True)
    index = load(work / "index.json")
    require(len(index) == 11179 and load(work / "top.json")["closure"] == CLOSURE, "wrong assembly")
    pieces, shared, overlay, cuts = plan(work, index, 950_000_000)
    print(
        "tracing",
        len(pieces),
        "sign groups",
        len(shared),
        "shared roots",
        len(overlay),
        "joining modules",
        flush=True,
    )
    cross = test(work, dest, index, check, stock)
    path = dest / "names.sqlite"
    db = sqlite3.connect(path)
    db.execute("PRAGMA cache_size=-32768")
    db.execute("CREATE TABLE inventory(name TEXT PRIMARY KEY, kind TEXT, part TEXT) WITHOUT ROWID")
    consumed = set()
    measurements = []
    counts = Counter()

    def register(label, data, summary, modules):
        require(not consumed & modules, "overlap in primary objects")
        consumed.update(modules)
        with db:
            db.executemany(
                "INSERT INTO inventory VALUES (?,?,?)",
                ((encode(k), v, label) for k, v in data.items()),
            )
        counts.update(data.values())
        measurements.append(summary)

    outside = set()
    helpers = set()
    for i, (extra, roots) in enumerate(pieces):
        label = f"signs-{i:03}"
        data, foreign, summary, modules, found = execute(
            work, index, dest, label, [], extra, roots, set()
        )
        require(modules == extra, "wrong generated modules")
        require(set(data.values()) <= {"def", "thm", "opaque"}, "primitive in generated sign")
        outside.update(foreign)
        helpers.update(found)
        register(label, data, summary, modules)
    require(not outside & cuts, "signs depend on one another")
    # Every reference not satisfied by the generating modules must be in the
    # common library. In particular no second group may supply such a name.
    for k in outside:
        require(
            db.execute("SELECT 1 FROM inventory WHERE name=?", (encode(k),)).fetchone() is None,
            "cross-group dependency",
        )
    label = "application"
    names = {tuple(TARGET.split("."))} | outside | BUILTINS
    providers = {(n, m) for n, m in helpers if n in outside}
    base, foreign, summary, modules, _ = execute(
        work, index, dest, label, shared, overlay, names, cuts, providers
    )
    # The leaf glue also mentions concrete layouts and interval witnesses
    # outside the .sign constant. Each must already belong to a real sign
    # traversal. This is a name census only. Bodies stay in the kernel inputs.
    uses = Counter()
    for k in foreign:
        require((*k[:-1], "sign") in cuts, f"unresolved external dependency {k}")
        row = db.execute("SELECT kind FROM inventory WHERE name=?", (encode(k),)).fetchone()
        require(row is not None, f"missing auxiliary declaration {k}")
        uses[k[-1] + "." + row[0]] += 1
    require(
        uses == {"layout.def": 2704, "indices.def": 831, "spot.def": 831, "interval.thm": 831},
        f"unexpected assembly references {uses}",
    )
    require({k for k, t in base.items() if t == "axiom"} == ALLOWED, "real axioms differ")
    register(label, base, summary, modules)
    require(consumed == index.keys(), "not every project module checked")
    signature = name_inventory(db.execute("SELECT name,kind FROM inventory ORDER BY name"))
    # Comparing a name list is an extra completeness control. It never substitutes
    # for the expression digests or for checking all the proof bodies.
    total = sum(counts.values())
    require(
        db.execute("SELECT count(*) FROM inventory").fetchone()[0] == total,
        "missing inventory records",
    )
    db.close()
    r = dict(
        status="INVENTORY ONLY",
        closure=CLOSURE,
        root=TARGET,
        helper_copies=len(providers),
        helper_names=sorted({dotted(k) for k, _ in providers}),
        auxiliary_references=dict(uses),
        modules=len(consumed),
        slots=len(cuts),
        builtin_roots=sorted(map(dotted, BUILTINS)),
        declarations=total,
        kinds=dict(counts),
        sign_proofs=counts["thm"] - summary["kinds"]["thm"],
        base_proofs=summary["kinds"]["thm"],
        **signature,
        sample=cross,
        real_axioms=sorted(map(dotted, ALLOWED)),
        stored_bytes=path.stat().st_size,
        local_cpu=round(time.process_time() - cpu, 3),
        wall=round(time.monotonic() - start_time, 3),
        max_rss_mb=max(p["cost"]["rss_mb"] for p in measurements),
        subprocess_cpu=round(sum(p["cost"]["cpu"] for p in measurements), 3),
        walks=len(measurements),
        unused_duplicates=sum(p["unused_duplicates"] for p in measurements),
        driver=digest(HERE / "Reach.lean"),
    )
    write(dest / "inventory.json", r)
    write(dest / "walks.json", measurements)
    print("INVENTORY ONLY", r, flush=True)


if __name__ == "__main__":
    measure(*(Path(a).resolve() for a in sys.argv[1:]))
