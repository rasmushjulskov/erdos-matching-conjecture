"""Deterministic theorem ownership and projections, independent of successful receipts."""

from collections import defaultdict
from functools import cache
from hashlib import sha256
from pathlib import Path
from proof import require, store, PINS
from plan import POLYS, OLD, SIGN, SEQUENCE, RAW_POLY, NS, MOD
import verify
from ledger import encode

ASSIGNMENT = "9fae60672d000fe4515bd94ada22a43d29347f39a60c7ab1d682effa764a58c7"


@cache
def assignments():
    data = Path(__file__).with_name("placements.tsv").read_bytes()
    require(sha256(data).hexdigest() == ASSIGNMENT, "changed pre-export placement census")
    return {
        tag: (int(count), h)
        for tag, count, h in (line.split() for line in data.decode().splitlines())
    }


def page_coverage(tag, names):
    count, h = assignments()[tag]
    actual = sha256("".join(n + "\n" for n in sorted(map(encode, names))).encode()).hexdigest()
    require(len(names) == count and actual == h, "wrong theorem assignment on " + tag)


def targets(spec, rows):
    if spec["kind"] == "leaf":
        return [("Erdos1020", "Stamp", "Dispatch", spec["modules"][0].split(".")[-1], "held")]
    if spec["kind"] == "poly":
        return [tuple((NS + s + ".sign").split(".")) for s in POLYS]
    return [rows[j][1] for j in spec["ids"]]


def label(spec, n):
    hits = []
    for i, mod in enumerate(spec["signs"]):
        token = SIGN.fullmatch(mod)[2]
        if n[:5] == tuple((NS + token).split(".")) or any(
            isinstance(f, str) and f.startswith(mod.split(".")[-1].removesuffix("Conclusion"))
            for f in n
        ):
            hits.append(i)
    require(len(hits) == 1, "sign ownership " + str(n))
    return hits[0]


def names_for(spec, rows, ref, fixed):
    """Cover exactly the named group, with global instances also checked at every use."""
    owners = {rows[j][1] for j in spec["ids"]}
    full = {n for n, item in ref.items() if item[0] == "thm"}
    missing = owners - full
    require(not missing, "missing owners: " + str(list(missing)[:3]))
    other = full - owners - fixed
    if spec["kind"] == "leaf":
        labs = {label(spec, n) for n in other}
        require(labs == set(range(len(spec["signs"]))), "missing sign group")
        for m in spec["signs"]:
            require(tuple((NS + SIGN.fullmatch(m)[2] + ".sign").split(".")) in other, "absent sign")
        owners.update(other)
    else:
        require(not other, "unplanned proofs: " + str(list(other)[:3]))
    return owners


def polynomial(ids, names, orig):
    groups = []
    last = None
    for j in ids:
        m = orig[names[j]]
        owner = next(p for p in POLYS if p in m)
        label = next(
            (x for x in ("Payload", "Forms", "Columns", "Gram", "Routes") if m.endswith(x)), ""
        )
        limit = {"Payload": 3, "Forms": 32, "Columns": 40, "Gram": 40, "Routes": 128}.get(
            label, 200
        )
        if (owner, label) != last or len(groups[-1]) >= limit:
            groups.append([])
            last = (owner, label)
        groups[-1].append(j)
    return groups


def level(m):
    if m.startswith(MOD + "SignWitnessDyadShared") or m.startswith(MOD + "SignWitnessWordShared"):
        return m, 64
    if m.startswith(MOD + "SignWitnessStripAgree"):
        return m, 480
    if (
        m.startswith(MOD + "MidCells")
        or m.startswith(MOD + "PocketAt33")
        or m.endswith(("LowLineY3Table", "LowLineRows"))
    ):
        return m, 64
    if m.startswith(MOD + "SignWitnessTable") or m.startswith(MOD + "Stamp"):
        return "tables", 180
    return "ordinary", 512


def partition(spec, rows, names, own):
    group = spec["kind"]
    ids = [j for j, n in enumerate(names) if n in own]
    src = {rows[i][1]: rows[i][0] for i in spec["ids"]}
    if group == "poly":
        return polynomial(ids, names, src)
    if group in ("legacy", "leaf"):
        buckets = defaultdict(list)
        for i in ids:
            n = names[i]
            if group == "leaf":
                k = len(spec["signs"]) if n in src else label(spec, n)
            else:
                k = spec["tokens"].index(OLD.match(src[n])[1])
            buckets[k].append(i)
        groups = [v for _, v in sorted(buckets.items())]
        count = len(spec["signs"]) + 1 if group == "leaf" else len(spec["tokens"])
        require(len(groups) == count, "incomplete batch")
        return groups
    groups = []
    previous = None
    for i in ids:
        cls, cap = level(src[names[i]])
        if group == "library":
            cls, cap = "library", 1800
        if group in ("joins", "final"):
            cls, cap = "glue", 500
        if cls != previous or len(groups[-1]) >= cap:
            groups.append([])
            previous = cls
        groups[-1].append(i)
    return groups


def selection(spec, rows, ref, fixed, sha, used):
    if spec["kind"] == "poly":
        require(sha == RAW_POLY, "different polynomial reference")
    own = names_for(spec, rows, ref, fixed)
    page_coverage(spec["tag"], own)
    thms = [n for n, v in ref.items() if v[0] == "thm"]
    groups = partition(spec, rows, thms, own)
    flat = [i for g in groups for i in g]
    require(
        len(set(flat)) == len(flat) == len(own) and {thms[i] for i in flat} == own,
        "incomplete split",
    )
    require(groups and all(groups), "empty primary partition")
    memo = dict(
        page=spec["tag"],
        raw=sha,
        target=PINS["matching"]["declaration_names_sha256"],
        groups=groups,
        used=used,
        order=SEQUENCE,
        reference=verify.union_digest(ref),
    )
    return memo, thms


def divide(indices):
    mid = len(indices) // 2
    require(mid > 0, "cannot subdivide one theorem")
    return indices[:mid], indices[mid:]


def piece_ids(groups, split):
    """Binary refinement is part of the proof plan. Every child is mandatory."""
    visited = set()

    def descend(name, ids):
        if name in split:
            visited.add(name)
            lo, hi = divide(ids)
            yield from descend(name + "L", lo)
            yield from descend(name + "R", hi)
        else:
            yield name, ids

    for i, g in enumerate(groups):
        yield from descend(f"{i:04d}", g)
    require(visited == set(split), "unreachable subdivision")


def project(temp, raw, pieces, repeats, turn):
    """The reader and NanoDa independently check the output of this program."""
    store(temp / "plan.json", [indices for name, indices in pieces])
    store(temp / "fixed.json", repeats)
    cost = turn.run(
        [
            verify.reader().with_name("project"),
            raw,
            temp / "plan.json",
            temp / "export",
            temp / "fixed.json",
        ],
        temp / "project.log",
    )
    for j, (name, _) in enumerate(pieces):
        src = temp / "export" / f"part-{j:04d}.ndjson"
        dest = temp / (name + ".ndjson")
        require(src.is_file() and not dest.exists(), "projection clash")
        src.replace(dest)
    return cost
