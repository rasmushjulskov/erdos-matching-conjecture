"""An atomic, conditional kernel receipt. Only the global composition can close it."""

import gzip
import json
from hashlib import sha256
import os
import subprocess

from budget import Turn as Turn
import verify
from prepare import CLOSURE, HERE, require, digest
from ledger import encode

VERSION = "nanoda_bin 0.4.31"
FORMAT = "emc.kernel.1"
PINS = json.loads((HERE / "pins.json").read_bytes())
TARGET = PINS["matching"]["declaration_names_sha256"]
INDEX = "d55fdbe9e8c766f840379cd8c787b77c9ea23b101ad088547905f7fcbc48a943"
FINAL = "8d1fbf48629ab30705d750a46ac02fa8635b01f1898e8f306fc538450b1fb7e3"


def canonical(data):
    return json.dumps(
        data, ensure_ascii=False, sort_keys=True, separators=(",", ":"), allow_nan=False
    ).encode()


def key(data):
    return sha256(canonical(data)).hexdigest()


def write_atomic(path, body):
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(path.suffix + ".partial")
    with tmp.open("wb") as f:
        f.write(body)
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp, path)
    fd = os.open(path.parent, os.O_RDONLY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def store(path, data):
    raw = canonical(data) + b"\n"
    if path.suffix == ".gz":
        raw = gzip.compress(raw, 2, mtime=0)
    write_atomic(path, raw)
    return sha256(raw).hexdigest()


def load(path):
    return json.loads(
        gzip.decompress(path.read_bytes()) if path.suffix == ".gz" else path.read_bytes()
    )


def tools():
    name = verify.nano()
    pin = os.environ.get("NANODA_SHA256", verify.MAC_NANO)
    require(digest(name) == pin, "unapproved kernel")
    version = subprocess.check_output([name, "--help"], text=True).splitlines()[0]
    require(version == VERSION, "wrong NanoDa version")
    return dict(nanoda=pin, version=version, catalog=digest(verify.reader()))


def official(standard, temp):
    std, _ = verify.read_catalog(standard, temp, "init", verify.STANDARD, piece=True)
    require({n for n, v in std.items() if v[0] == "axiom"} == verify.ALLOWED, "Init policy")
    return std


def check_records(items, expected, std, fixed, known):
    """Reconstruct permissions independently of the projector. A pending import
    must have its exact interface and an earlier owner in the final ledger."""
    owners, imports, repeated = set(), set(), set()
    policy = set()
    entries = []
    for n, item in items.items():
        kind, sig, body = item
        require(n in expected, "foreign declaration " + verify.dotted(n))
        original = expected[n]
        if kind == "axiom" and n not in verify.ALLOWED:
            require(n not in fixed, "cut instance")
            require(original[0] in ("axiom", "thm") and sig == original[1], "changed import")
            if original[0] == "axiom":
                require(item == original, "changed reference placeholder")
            imports.add(n)
            policy.add(n)
            role = "use"
        else:
            require(item == original, "changed declaration: " + verify.dotted(n))
            if n in std:
                require(std[n] == item, "changed Init constant")
            if kind == "quot":
                require(n in std, "unknown primitive")
            if kind == "axiom":
                require(n in verify.ALLOWED, "extra axiom")
                policy.add(n)
            role = "full"
            if kind == "thm":
                if n in known:
                    owners.add(n)
                    role = "own"
                else:
                    require(n in fixed, "unplanned repeat " + verify.dotted(n))
                    repeated.add(n)
                    role = "repeat"
        entries.append([n, kind, sig, body, role])
    require(known and owners == known, "wrong theorem group")
    names = sorted(verify.dotted(n) for n in policy)
    require(len(names) == len(set(names)), "ambiguous permitted spelling")
    return entries, names, len(imports), len(repeated)


def prove(path, temp, page, piece, names, expected, std, fixed, binding, binaries, budget):
    before = digest(path)
    items, scan = verify.read_catalog(path, temp, "piece", before, piece=True)
    entries, allowed, imports, rechecks = check_records(items, expected, std, fixed, names)
    require(binaries == tools(), "changed checker")
    stats = verify.check_kernel(path, temp, "piece", before, allowed, len(items))
    require(binaries == tools(), "changed checker during check")
    budget.guard(full=True)
    return dict(
        format=FORMAT,
        page=page,
        piece=piece,
        scope=TARGET,
        closure=CLOSURE,
        source_index=INDEX,
        final_sources=FINAL,
        instance_policy=PINS["instances"],
        binding=binding,
        tools=binaries,
        sha256=before,
        bytes=path.stat().st_size,
        declared=len(items),
        owners=len(names),
        imports=imports,
        rechecks=rechecks,
        owner_digest=key(sorted(map(encode, names))),
        policy=allowed,
        read=scan,
        nanoda=stats,
        log_sha256=digest(temp / "piece.nano.log"),
        entries=entries,
    )
