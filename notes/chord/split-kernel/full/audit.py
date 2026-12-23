"""Re-read conditional proof receipts. No trust in the proposed graph or permissions."""

import math
import re
from proof import (
    load,
    key,
    require,
    digest,
    FORMAT,
    VERSION,
    INDEX,
    FINAL,
    TARGET,
    PINS,
    CLOSURE,
    check_records,
    verify,
)
from ledger import encode
from groups import selection, piece_ids


def entries(raw):
    result = {tuple(n): (k, s, h) for n, k, s, h in raw}
    require(len(result) == len(raw), "duplicate declaration")
    for n, (k, s, h) in result.items():
        require(
            k in ("thm", "def", "opaque", "axiom", "inductive", "quot")
            and n
            and all(type(f) is str or type(f) is int and f >= 0 for f in n)
            and all(re.fullmatch("[a-f0-9]{64}", a) for a in [s, h]),
            "bad declaration",
        )
    return result


def robust(record, spec, piece, bind, approved):
    require(
        record["format"] == FORMAT
        and record["page"] == spec["tag"]
        and record["piece"] == piece
        and record["scope"] == TARGET
        and record["closure"] == CLOSURE
        and record["source_index"] == INDEX
        and record["final_sources"] == FINAL
        and record["instance_policy"] == PINS["instances"]
        and record["binding"] == bind
        and record["tools"]["version"] == VERSION,
        "wrong receipt context",
    )
    require(record["tools"] in approved, "unapproved checker or kernel")
    require(
        record["bytes"] > 0
        and record["declared"] == len(record["entries"])
        and all(re.fullmatch("[0-9a-f]{64}", record[k]) for k in ("sha256", "log_sha256")),
        "bad input size, count or hash",
    )
    for step in ("nanoda", "read"):
        cost = record[step]
        require(
            cost["exit"] == 0
            and 0 < cost["rss_mb"] <= 12000
            and 0 <= cost["footprint_mb"] <= 12000
            and all(math.isfinite(cost[n]) and cost[n] >= 0 for n in ("cpu", "wall")),
            "failed or oversized kernel",
        )


def audit_piece(folder, sig, ref, spec, tag, bind, owners, approved, standard, fixed):
    path = folder / (tag + ".json.gz")
    require(digest(path) == sig, "receipt digest mismatch")
    record = load(path)
    robust(record, spec, tag, bind, approved)
    part = entries([v[:4] for v in record["entries"]])
    actual, allowed, imports, again = check_records(part, ref, standard, fixed, owners)
    require(
        all(a[4] == b[4] and len(b) == 5 for a, b in zip(actual, record["entries"], strict=True)),
        "changed proof role",
    )
    require(
        record["owners"] == len(owners)
        and record["imports"] == imports
        and record["rechecks"] == again
        and record["policy"] == allowed
        and record["owner_digest"] == key(sorted(map(encode, owners))),
        "changed partition or permissions",
    )
    return record


def breakdown(folder, groups):
    splits = load(folder / "split.json") if (folder / "split.json").exists() else {}
    ids = dict(piece_ids(groups, splits))
    current = load(folder / "current.json") if (folder / "current.json").exists() else {}
    require(current.keys() <= ids.keys(), "receipt outside partition")
    return splits, ids, current


def inspect(folder, ref, memo, spec, rows, standard, fixed, approved, accept, *, complete):
    """Repeat ownership, reference coverage and policy checks from the stored terms."""
    proposed, thms = selection(spec, rows, ref, fixed, memo["raw"], memo["used"])
    require(proposed == memo, "wrong grouping or reference inventory")
    bind = key(memo)
    split, ids, current = breakdown(folder, memo["groups"])
    if complete:
        require(ids.keys() == current.keys(), "incomplete group")
    covered = set()
    full = set()
    count = 0
    peak = cpu = 0
    nbytes = 0
    for tag, group in ids.items():
        if tag not in current:
            continue
        owners = {thms[j] for j in group}
        record = audit_piece(
            folder, current[tag], ref, spec, tag, bind, owners, approved, standard, fixed
        )
        count += len(owners)
        for n, k, sg, h, role in record["entries"]:
            n = tuple(n)
            covered.add(n)
            if role != "use":
                full.add(n)
        peak = max(peak, record["nanoda"]["footprint_mb"], record["nanoda"]["rss_mb"])
        cpu += record["nanoda"]["cpu"]
        nbytes += record["bytes"]
        accept(record)
    if complete:
        require(covered == ref.keys(), "missing reference declarations")
        require(
            all(k in full or v[0] == "axiom" and k not in verify.ALLOWED for k, v in ref.items()),
            "missing definition, instance, proof or real axiom",
        )
    return dict(
        binding=bind,
        receipts=key(current),
        splits=key(split),
        page=spec["tag"],
        owners=count,
        pieces=len(current),
        peak_mb=peak,
        cpu_s=round(cpu, 3),
        inputs=nbytes,
    )


def restore(folder):
    req = load(folder / "reference.json.gz")
    return entries(req), load(folder / "group.json.gz")


def sealed(folder, spec, plan):
    """Cheap resumption check. The final pass also checks every content hash."""
    path = folder / "sealed.json"
    if not path.exists():
        return False
    data = load(path)
    require(data["page"] == spec["tag"] and data["plan"] == plan, "page identity changed")
    hashes = load(folder / "current.json")
    splits = load(folder / "split.json") if (folder / "split.json").exists() else {}
    require(
        key(hashes) == data["receipts"]
        and len(hashes) == data["pieces"]
        and key(splits) == data["splits"]
        and hashes,
        "changed receipt list",
    )
    require(
        all(
            re.fullmatch(r"[0-9]{4,}[LR]*", p) and (folder / (p + ".json.gz")).is_file()
            for p in hashes
        ),
        "missing sealed receipt",
    )
    require(
        digest(folder / "input.json.gz") == data["source"]
        and digest(folder / "group.json.gz") == data["group"]
        and (folder / "reference.json.gz").is_file(),
        "missing or changed sealed inputs",
    )
    return True
