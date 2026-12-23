"""Small inventory from the read-only run record. Do not mix the 65 earlier signs into 2704."""

from collections import Counter, defaultdict
import json
from pathlib import Path
import sys

from prepare import CLOSURE, RECEIPT, PILOTS, digest, require, write
from bounded import EXTREMES
from bridges import MORE


def census(work, assembly):
    receipt = assembly / "runs/20261223-052204-low65.json"
    require(digest(receipt) == RECEIPT, "assembly receipt")
    data = json.loads(receipt.read_bytes())
    require(data["closure"] == CLOSURE, "wrong root")
    modules = json.loads((work / "index.json").read_bytes())
    needed = {s for part in data["leaves"] for s in part}
    require(len(needed) == data["used"] == data["wanted"] == 2704, "wrong slot set")
    ledger = {
        int(i): (key, ix, archive)
        for i, key, ix, archive in (
            line.split() for line in (assembly / "bank/ledger.tsv").read_text().splitlines()
        )
    }
    selected = {}
    for path in (assembly / "bank/scans").glob("*.json"):
        for i, key, ix, archive, name, files, form in json.loads(path.read_bytes()):
            if i not in needed or ledger[i] != (key, ix, archive):
                continue
            typ = {"word": "Word", "rect": "Rect", "strip": "Strip", "present": "Dyad"}[form]
            prefix = f"SignWitness{typ}{name}"
            alone = []
            for file, h in files:
                if file.startswith(prefix):
                    m = "Erdos1020General." + file.removesuffix(".lean")
                    e = modules[m]
                    require(h == e["source"] and not e.get("ambiguous"), f"bad object address {m}")
                    alone.append(m)
            require(alone, f"no modules for {i}")
            addresses = sorted(alone)
            require(i not in selected or selected[i][1] == addresses, "conflicting scans")
            kind = typ
            if typ == "Rect":
                kind += "-" + name[0]
            if typ == "Dyad":
                kind += "-strip" if 235 <= i <= 265 else "-point"
            selected[i] = (kind, addresses)
    require(set(selected) == needed, "incomplete slot inventory")
    sizes = {
        m: (work / "lib").joinpath(*m.split(".")).with_suffix(".olean").stat().st_size
        for m in set(m for _, mods in selected.values() for m in mods)
    }
    require(
        len(sizes) == sum(len(mods) for _, mods in selected.values()), "module shared across signs"
    )
    groups = defaultdict(list)
    for i, (kind, mods) in selected.items():
        groups[kind].append((sum(sizes[m] for m in mods), i))
    result = {}
    for k, g in sorted(groups.items()):
        a = sorted(g)
        b = [s for s, i in a]
        result[k] = dict(
            count=len(g),
            bytes=sum(b),
            min=a[0],
            median=a[len(g) // 2],
            p95=a[len(g) * 95 // 100],
            largest=a[-1],
            bucket_mb=dict(Counter(x // 1000000 for x in b)),
            samples={i: s for s, i in a if i in {x[0] for x in PILOTS + EXTREMES + MORE}},
        )
        print(k, result[k])
    legacy = [
        m
        for m in modules
        if m.startswith("Erdos1020General.SignWitnessDyad") and m.endswith("Conclusion")
    ]
    require(len(legacy) == 65, "legacy sign count")

    def nbytes(m):
        return (work / "lib").joinpath(*m.split(".")).with_suffix(".olean").stat().st_size

    others = {
        m.split(".")[-1]: sum(
            nbytes(k) for k in modules if k.startswith(m.removesuffix("Conclusion"))
        )
        for m in legacy
    }
    sample = others["SignWitnessDyadMediumK10R3Conclusion"]
    legacy_group = dict(
        count=len(others),
        minimum=min(others.values()),
        maximum=max(others.values()),
        bytes=sum(others.values()),
        sample=sample,
    )
    out = dict(
        closure=CLOSURE,
        legacy=legacy_group,
        objects=data["object_bytes"],
        sign_objects=sum(sizes.values()),
        other=data["object_bytes"] - sum(sizes.values()),
        leaves=len(data["leaves"]),
        slots=len(needed),
        cases=result,
    )
    write(work / "census.json", out)
    return out


if __name__ == "__main__":
    census(*[Path(p).resolve() for p in sys.argv[1:]])
