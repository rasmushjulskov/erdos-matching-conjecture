"""Fixed pages for the one matching theorem. No proof credit from a plan."""

from collections import defaultdict, Counter
import itertools
from pathlib import Path
import json
import re
import sys

from proof import INDEX, FINAL, PINS, TARGET, key, store, load
from prepare import CLOSURE, RECEIPT, NS, digest, require
from bounded import MOD
from verify import MATCHING
from budget import Turn

PLAN = "b99a769c7ddf3136d25b03acfc665e8e03f97b8e77ef73097f9fcb3b7356cd0e"
SCOPE = "e1b02a0393614bd3a6ab2031d04bb67ed2d25d1820dd6ee6b78154f61bef8bb1"
SEQUENCE = "18f612b59f259761bcd16cef3ed4947a4ee3260148f818b64f801d71f290cd5c"
OLD = re.compile(r"Erdos1020General\.SignWitnessDyad([A-Za-z]+K\d+R\d+)")
POLYS = ["P15dc4394f", "Pec1cb68a5"]
LAST = [MOD + "StampClosing", MOD + "StampTheorem"]
OVERLAY = "e848b0ce57915bec3a9c5ed06ace3df5b0dd76683b5999ca29cb3f667ff46346"
SIGN = re.compile(r"Erdos1020General\.SignWitness(Word|Strip|Rect)(.+)Conclusion")
RAW_POLY = "b14047dd7d4c94a3c514e97fa6f7d0aef78d1c38c850cdf719fc0a5c2d85b919"


def poly(n):
    return len(n) > 4 and n[:4] == tuple(NS.rstrip(".").split(".")) and n[4] in POLYS


def table(path):
    records = [entry.split() for entry in path.read_text().splitlines()]
    result = {name: h for h, name in records}
    require(len(records) == len(result) == 11179, "bad source manifest")
    return result


def charges(work, index):
    return {
        m: (work / "lib").joinpath(*m.split(".")).with_suffix(".olean").stat().st_size
        for m in index
    }


def minimal(modules, index):
    modules = set(modules)
    ancestors = set()
    todo = list(modules)
    while todo:
        n = todo.pop()
        for p in index.get(n, {}).get("imports", ()):
            if p not in ancestors:
                ancestors.add(p)
                todo.append(p)
    return sorted(modules - ancestors)


def sources(base, assembly):
    x = base / "input"
    rec = assembly / "runs/20261223-052204-low65.json"
    old = rec.with_suffix(".closure")
    final = assembly / "rebuild/final/expected.closure"
    require(
        digest(rec) == RECEIPT and digest(old) == CLOSURE and digest(final) == FINAL, "source pins"
    )
    original, changed = table(old), table(final)
    require(
        original.keys() == changed.keys()
        and {n for n in original if original[n] != changed[n]} == set(LAST),
        "unexpected changes",
    )
    for n in LAST:
        require(
            digest((final.parent.joinpath(*n.split("."))).with_suffix(".lean")) == changed[n], n
        )
    require(
        digest(x / "index.json") == INDEX and digest(x / "order") == SEQUENCE, "unrecognized input"
    )
    idx = load(x / "index.json")
    require({n: obj["source"] for n, obj in idx.items()} == original, "inconsistent source table")
    return load(rec), idx


def ordered(work):
    require(
        digest(work / "order") == SEQUENCE and digest(work / "extra") == OVERLAY, "ordering pin"
    )
    rows = [(m, tuple(n)) for m, n in map(json.loads, (work / "order").open())]
    require(len(rows) == len({n for m, n in rows}) == 157058, "base coverage")
    return rows, (work / "extra").read_text().splitlines()


def addresses(assembly, idx, leaves):
    required = set(itertools.chain.from_iterable(leaves))
    require(len(required) == sum(map(len, leaves)) == 2704 and len(leaves) == 372, "wrong slots")
    ledger = {
        int(i): (key, ix, archive)
        for i, key, ix, archive in (
            s.split() for s in (assembly / "bank/ledger.tsv").read_text().splitlines()
        )
    }
    result = {}
    for path in (assembly / "bank/scans").glob("*.json"):
        for i, k, ix, archive, label, files, form in load(path):
            if i not in required or ledger[i] != (k, ix, archive):
                continue
            kind = {"word": "Word", "strip": "Strip", "rect": "Rect"}[form]
            mod = MOD + "SignWitness" + kind + label + "Conclusion"
            require(
                idx[mod]["source"] == dict(files)[mod.removeprefix(MOD) + ".lean"],
                "bad sign source",
            )
            require(result.setdefault(i, mod) == mod, "ambiguous slot")
    require(result.keys() == required and len(set(result.values())) == 2704, "missing sign")
    return result


def make(base, assembly):
    x = base / "input"
    rec, index = sources(base, assembly)
    rows, extras = ordered(x)
    special = set(extras)
    volumes = charges(x, index)
    leaves = rec["leaves"]
    mapping = addresses(assembly, index, leaves)
    by_module = defaultdict(list)
    for i, (mod, _) in enumerate(rows):
        by_module[mod].append(i)
    pages = []

    # Owners are fixed by typed name. Export indices are local to a single file.
    def page(tag, typ, ids, imports, **rest):
        pages.append(dict(tag=tag, kind=typ, ids=ids, modules=sorted(imports), **rest))

    base_indices = []
    legacy = defaultdict(list)
    polynomial = []
    downstream = []
    for i, (m, n) in enumerate(rows):
        if m in special:
            continue
        if poly(n):
            polynomial.append(i)
        elif match := OLD.match(m):
            legacy[match[1]].append(i)
        elif legacy and m.startswith(MOD + "Stamp"):
            downstream.append(i)
        else:
            base_indices.append(i)
    require(len(polynomial) == 6849 and len(legacy) == 63, "changed legacy layout")

    def tranche(ids, typ, cap, byte_limit):
        count = 0
        batch = []
        mods = set()
        weight = 0

        def flush():
            nonlocal count, batch, mods, weight
            if batch:
                # The library is imported by actual project modules. Its source
                # declarations have no project path, so also supply one consumer.
                local = {m for m in mods if m in index}
                if local != mods:
                    local.update((x / "modules").read_text().splitlines())
                page(f"{typ}-{count:03d}", typ, batch, minimal(local, index))
                count += 1
                batch, mods, weight = [], set(), 0

        for i in ids:
            m, n = rows[i]
            weight_here = volumes.get(m, 0) if m not in mods else 0
            if len(batch) >= cap or (batch and weight + weight_here > byte_limit):
                flush()
                weight_here = volumes.get(m, 0)
            batch.append(i)
            mods.add(m)
            weight += weight_here
        flush()

    lib = [i for i in base_indices if rows[i][0] not in index]
    core = [i for i in base_indices if rows[i][0] in index]
    require(len(lib) == 18323, "library size changed")
    tranche(lib, "library", 4500, 140_000_000)
    tranche(core, "core", 2600, 90_000_000)
    page("poly", "poly", polynomial, [MOD + "SignWitnessDyad" + p + "Conclusion" for p in POLYS])
    for start in range(0, len(legacy), 5):
        tokens = list(legacy)[start : start + 5]
        ids = sum((legacy[token] for token in tokens), [])
        page(
            f"legacy-{start // 5:02d}",
            "legacy",
            ids,
            [MOD + "SignWitnessDyad" + token + "Conclusion" for token in tokens],
            tokens=tokens,
        )
    tranche(downstream, "application", 1400, 85_000_000)
    for slots in leaves:
        m = MOD + "StampSlots" + str(slots[0])
        mods = [mapping[i] for i in slots]
        require(
            set(mods) == {v for v in index[m]["imports"] if SIGN.fullmatch(v)},
            "leaf address mismatch",
        )
        page(f"leaf-{slots[0]:04d}", "leaf", by_module[m], [m], slots=slots, signs=mods)
    top = [m for m in extras if m not in LAST]
    merges = [
        i for i, (m, n) in enumerate(rows) if m in special and m.startswith(MOD + "StampHeld")
    ]
    page("joins", "joins", merges, [MOD + "StampHeldSlots", MOD + "StampLow65Final"], overlay=top)
    for i, m in enumerate(LAST):
        page(
            ["closing", "theorem"][i],
            "final",
            by_module[m],
            [MOD + "StampHeldSlots", MOD + "StampLow65Final"],
            overlay=top + LAST[: i + 1],
        )
    require(
        sorted(i for item in pages for i in item["ids"]) == list(range(len(rows))),
        "partition error",
    )
    require(
        len({p["tag"] for p in pages}) == len(pages) and all(p["ids"] for p in pages),
        "duplicate or empty page",
    )
    require(
        rows[pages[-1]["ids"][0]][1] == tuple(MATCHING.split(".")) and len(pages[-1]["ids"]) == 1,
        "wrong target",
    )
    require(
        len(set(itertools.chain.from_iterable(q.get("signs", []) for q in pages))) == 2704,
        "roster mismatch",
    )
    proposal = dict(
        version=1,
        goal=MATCHING,
        scope=TARGET,
        source=CLOSURE,
        final=FINAL,
        objects=INDEX,
        sequence=SEQUENCE,
        instances=PINS["instances"],
        pages=pages,
    )
    require(key(proposal) == PLAN, "different full plan")
    out = x / "plan.json.gz"
    if out.exists():
        require(load(out) == proposal, "refusing to alter an existing plan")
    else:
        store(out, proposal)
    print("plan", key(proposal), len(pages), Counter(p["kind"] for p in pages), flush=True)
    for p in pages:
        if p["kind"] in ("application", "core", "library"):
            print(
                p["tag"],
                len(p["ids"]),
                rows[p["ids"][0]][0],
                rows[p["ids"][-1]][0],
                len(p["modules"]),
            )
    return proposal


if __name__ == "__main__":
    base, assembly = [Path(x).resolve() for x in sys.argv[1:]]
    turn = Turn(base)
    make(base, assembly)
