"""Check theorem-by-theorem composition. The partitioner is outside the trust boundary.

The caller supplies the expected hash of a fresh unmodified Lean export and
the names of its roots. Never take that hash from the proposed partitions.
No provided axiom policy, manifests of owners, or cached success logs are used.
"""

import argparse
import json
import os
from pathlib import Path
import re

from meter import run
from prepare import AXIOMS, HERE, digest, require, write

# Unmodified stock writer on Init, with Quot primitives and exactly these three roots.
STANDARD = "f1fc7dbbf5974db17042e097ee275e843c19c5c71d8737cfaa832a21ed8ba976"
MAC_NANO = "cd46b91a3273d56e0c65e447e672a97f3fd9568c117ff6606d5602f1f14eaf91"
ALLOWED = {tuple(a.split(".")) for a in AXIOMS}
MATCHING = "Erdos1020.Stamp.Dispatch.StampTheorem.erdos_1020"


def dotted(path):
    return ".".join(map(str, path))


def reader():
    return Path(os.environ["CARGO_TARGET_DIR"]).resolve() / "release/catalog"


def nano():
    return Path(os.environ["NANODA_BIN"]).resolve()


def read_instances(path, sha):
    require(digest(path) == sha, "changed instance list")
    raw = json.loads(path.read_bytes())
    fixed = {tuple(n) for n in raw}
    require(fixed and len(fixed) == len(raw) and digest(path) == sha, "invalid instance list")
    return fixed


def read_catalog(path, directory, label, expected, *, piece=False):
    require(digest(path) == expected, f"changed input {path}")
    index = directory / (label + ".catalog")
    with index.open("wb") as f:
        cost = run(
            [reader(), path, *(["--piece"] if piece else [])],
            directory / (label + ".read.log"),
            out=f,
        )
    require(digest(path) == expected, "changed while indexing")
    decls = {}
    with index.open() as f:
        for line in f:
            path, kind, sig, full = json.loads(line)
            key = tuple(path)  # numeric name parts must survive; do not key by printed names
            require(key not in decls, f"duplicate declaration {key}")
            decls[key] = (kind, sig, full)
    require(decls, "empty catalog")
    return decls, cost


def validate_reference(standard, ref, roots):
    require({k for k, v in standard.items() if v[0] == "axiom"} == ALLOWED, "standard inventory")
    require(roots and len(set(roots)) == len(roots), "expected distinct roots")
    for root in roots:
        key = tuple(root.split("."))
        require(key in ref and ref[key][0] == "thm", f"missing root theorem {root}")
    for k, v in ref.items():
        if v[0] == "axiom":
            require(k in ALLOWED, "extra real axiom " + dotted(k))
        if v[0] == "quot":
            require(k in standard, "unexpected quotient primitive " + dotted(k))
        if k in standard:
            require(v == standard[k], "changed Lean primitive or standard axiom " + dotted(k))


def compare(ref, owners, part, repeats=frozenset(), fixed=frozenset()):
    """Check all imports against earlier *accepted* pieces before adding any owners."""
    own, again, imports, axioms = set(), set(), set(), set()
    for name, item in part.items():
        expected = ref.get(name)
        if expected is None:
            raise ValueError(f"unknown {item[0]} {name}")
        kind, sig, _ = item
        if kind == "axiom" and expected[0] == "thm":
            require(name not in fixed, f"instance proof cut {name}")
            require(sig == expected[1], f"changed assumption type or universes {name}")
            require(name in owners, f"forward import or cycle {name}")
            imports.add(name)
        else:
            require(item == expected, f"changed {expected[0]} or declaration kind {name}")
            if kind == "thm":
                if name in owners:
                    require(name in repeats, f"duplicate theorem owner {name}")
                    again.add(name)
                else:
                    own.add(name)
            if kind == "axiom":
                require(name in ALLOWED, f"extra axiom {name}")
                axioms.add(name)
    require(again == repeats, "unmatched requested proof replay")
    require(own, "piece has no new proof")
    # NanoDa uses the dotted spelling. Every structured identity was checked above.
    names = sorted(map(dotted, imports | axioms))
    require(len(names) == len(set(names)), "ambiguous axiom spelling")
    return own, imports, axioms, names


def check_kernel(path, directory, label, expected, allowed, count=None):
    policy = dict(
        use_stdin=False,
        export_file_path=str(path.resolve()),
        permitted_axioms=allowed,
        unpermitted_axiom_hard_error=True,
        num_threads=1,
        nat_extension=True,
        string_extension=True,
        print_success_message=True,
        pp_to_stdout=True,
        pp_declars=[],
    )
    file = directory / (label + ".nano.json")
    write(file, policy)
    require(digest(path) == expected, "changed after comparing interfaces")
    log = directory / (label + ".nano.log")
    stats = run([nano(), file.resolve()], log, cwd=directory)
    require(
        digest(path) == expected and json.loads(file.read_bytes()) == policy,
        "changed during kernel check",
    )
    checked = re.findall(r"^Checked (\d+) declarations? with no errors$", log.read_text(), re.M)
    require(
        len(checked) == 1 and (count is None or int(checked[0]) == count),
        f"NanoDa count mismatch: {checked}, expected {count}",
    )
    return stats


def union_digest(ref):
    from hashlib import sha256

    h = sha256()
    for line in sorted(
        json.dumps([k, *v], ensure_ascii=False, separators=(",", ":")) for k, v in ref.items()
    ):
        h.update(line.encode() + b"\n")
    return h.hexdigest()


def finish(ref, owners, covered):
    missing = {n for n, item in ref.items() if item[0] == "thm"} - owners.keys()
    require(not missing, f"missing theorem owners {len(missing)}: {list(missing)[:3]}")
    require(covered == ref.keys(), "missing definition, inductive, primitive or axiom")


def compare_scope(actual, expected):
    for k in ["theorem_names_sha256", "declaration_names_sha256", "kinds"]:
        require(actual[k] == expected[k], "coverage mismatch " + k)


def check_matching_scope(ledger, result):
    """A claim about the final theorem must also match a separate object walk."""
    from upper import type_guard

    pins = json.loads((HERE / "pins.json").read_bytes())
    require("matching" in pins, "final theorem coverage has not been pinned")
    require(result["axioms"] == sorted(AXIOMS), "unexpected final axioms")
    compare_scope(result, pins["matching"])
    ref, _ = ledger.earlier([tuple(MATCHING.split(".")), ("Erdos1020", "Problem")])
    return type_guard(ref)


def extend(ref, chunk, fixed=frozenset()):
    """Union of independently anchored exports. Resolve assumptions only backwards.

    This preparatory check concerns the reference files. compare() will
    separately require the actual proofs to precede every use in NanoDa.
    """
    for name, item in chunk.items():
        prev = ref.get(name)
        if item[0] == "axiom" and name not in ALLOWED:
            require(name not in fixed, "instance omitted from reference " + dotted(name))
            require(
                prev is not None and prev[0] == "thm" and item[1] == prev[1],
                "unresolved or changed reference assumption " + dotted(name),
            )
        elif prev is not None:
            require(prev == item, "different declaration in two exports " + dotted(name))
    for name, item in chunk.items():
        ref.setdefault(name, item)


def verify(standard, reference, expected, roots, paths, output, rechecks=None, fixed=frozenset()):
    return pages(standard, [(reference, expected, roots, paths)], output, rechecks, fixed)


def pages(standard, inputs, output, rechecks=None, fixed=frozenset()):
    """Read each page, check all its pieces and seal it before accepting the next.

    Inputs may be an iterator. Its previous files need not be retained after
    the iterator is advanced. No prior log, database or policy is an input.
    """
    from ledger import Ledger

    require(not output.exists(), "use a new audit directory")
    output.mkdir(parents=True)
    tools = {p.name: digest(p) for p in (reader(), nano())}
    require(digest(nano()) == os.environ.get("NANODA_SHA256", MAC_NANO), "wrong NanoDa executable")
    std, _ = read_catalog(standard, output, "standard", STANDARD)
    rechecks = rechecks or {}
    result = dict(
        tools=tools, roots=[], root_owners={}, additional=[], pieces=[], instance_theorems=0
    )
    ledger = Ledger(output / "declarations.sqlite")
    try:
        for page, (path, pin, roots, files) in enumerate(inputs):
            require(
                files and not set(roots).intersection(result["roots"]),
                "empty page or duplicate root",
            )
            tag = f"reference-{page:04}" if page else "reference"
            raw, reading = read_catalog(path, output, tag, pin)
            ref, owners = ledger.earlier(raw)
            existing = set(ref)
            if page:
                require(
                    all(raw.get(tuple(n.split(".")), ("absent",))[0] == "thm" for n in roots),
                    "missing full proof of reference root",
                )
                extend(ref, raw, fixed)
                result["additional"].append(dict(sha256=pin, roots=roots, read=reading))
            else:
                ref = raw
                result.update(reference=pin, reference_read=reading)
            del raw
            validate_reference(std, ref, roots)
            instances = fixed & ref.keys()
            require(all(ref[n][0] == "thm" for n in instances), "invalid instance inventory")
            result["instance_theorems"] += len(instances - existing)
            covered = set(existing)
            inputs_seen = []
            for piece in files:
                i = len(result["pieces"])
                label = f"part-{i:04}"
                sha = digest(piece)
                part, scan = read_catalog(piece, output, label, sha, piece=True)
                repeats = set(rechecks.get(i, ()))
                repeats.update(instances & part.keys() & owners.keys())
                own, imports, axs, allowed = compare(ref, owners, part, repeats, instances)
                edges = sorted({owners[n] for n in imports})
                require(all(k < i for k in edges), "non-decreasing proof dependency")
                print(
                    label,
                    len(own),
                    "new proofs,",
                    len(imports),
                    "imports,",
                    piece.stat().st_size,
                    "bytes, checking",
                    flush=True,
                )
                stats = check_kernel(piece, output, label, sha, allowed, len(part))
                owners.update({n: i for n in own})
                covered.update(part)
                inputs_seen.append((piece, sha))
                record = dict(
                    index=i,
                    page=page,
                    proof_count=len(own),
                    imported=len(imports),
                    axioms=sorted(map(dotted, axs)),
                    depends=edges,
                    rechecked=sorted(map(dotted, repeats)),
                    size=piece.stat().st_size,
                    sha256=sha,
                    declarations=len(part),
                    read=scan,
                    nanoda=stats,
                )
                write(output / (label + ".ok.json"), record)
                result["pieces"].append(record)
                print(label, stats, flush=True)
                del part
            finish(ref, owners, covered)
            require(digest(path) == pin, "changed reference page")
            require(all(digest(f) == h for f, h in inputs_seen), "changed accepted piece")
            require({p.name: digest(p) for p in (reader(), nano())} == tools, "changed checker")
            result["roots"].extend(roots)
            result["root_owners"].update({r: owners[tuple(r.split("."))] for r in roots})
            ledger.add(ref, existing, owners)
            print("sealed page", page, len(ref) - len(existing), "new declarations", flush=True)
            del ref, owners, existing, covered
        require(
            result["pieces"] and set(rechecks) <= set(range(len(result["pieces"]))),
            "empty audit or unknown recheck piece",
        )
        require(digest(standard) == STANDARD, "changed standards")
        kinds, axioms = ledger.stats()
        require(set(axioms) <= ALLOWED, "unexpected real axioms")
        require(kinds["thm"] == sum(r["proof_count"] for r in result["pieces"]), "wrong total")
        result.update(
            status="PASS",
            owners=kinds["thm"],
            inventory=ledger.inventory(),
            kinds=kinds,
            declarations=sum(kinds.values()),
            axioms=sorted(map(dotted, axioms)),
            **ledger.names(),
        )
        if MATCHING in result["roots"]:
            result["problem_signature"] = check_matching_scope(ledger, result)
    finally:
        ledger.close()
    write(output / "report.json", result)
    print(
        "PASS",
        result["owners"],
        "distinct proofs,",
        len(result["pieces"]),
        "pieces,",
        result["axioms"],
        flush=True,
    )
    return result


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--standard", required=True, type=Path)
    p.add_argument("--reference", required=True, type=Path)
    p.add_argument("--sha256", required=True)
    p.add_argument("--root", required=True, action="append")
    p.add_argument("--out", required=True, type=Path)
    p.add_argument("--instances", required=True, type=Path)
    p.add_argument("--instance-sha256", required=True)
    p.add_argument("pieces", nargs="+", type=Path)
    a = p.parse_args()
    fixed = read_instances(a.instances, a.instance_sha256)
    verify(a.standard, a.reference, a.sha256, a.root, a.pieces, a.out, fixed=fixed)
