"""Small executable adversarial controls. Includes a real two-piece assumption cycle."""

import copy
from hashlib import sha256
import json
from pathlib import Path
import sys

import verify
from prepare import require, digest, write
from meter import run


def rows(path):
    return [json.loads(line) for line in path.read_bytes().splitlines()]


def emit(d, name, data):
    p = d / (name + ".ndjson")
    p.write_text(
        "".join(
            json.dumps(x, ensure_ascii=False, separators=(",", ":"), sort_keys=True) + "\n"
            for x in data
        )
    )
    return p


def assumption(t):
    return {
        "axiom": dict(name=t["name"], levelParams=t["levelParams"], type=t["type"], isUnsafe=False)
    }


def cycle(d, data):
    # right and saved have the same type. Each one can be proved by assuming the
    # other. Neither file alone detects that their composition would be circular.
    namespace = next(r["in"] for r in data if r.get("str") == dict(pre=0, str="SplitExample"))
    right, keep = [
        next(r["in"] for r in data if r.get("str") == dict(pre=namespace, str=name))
        for name in ["right", "saved"]
    ]
    thm = next(r["thm"] for r in data if "thm" in r and r["thm"]["name"] == right)
    saved = next(r["def"] for r in data if "def" in r and r["def"]["name"] == keep)
    require(thm["type"] == saved["type"], "unexpected fixture")
    base = [r for r in data if "thm" not in r and r.get("def", {}).get("name") != keep]

    def make(i, j):
        proof = next(r["ie"] for r in data if r.get("const") == {"name": j, "us": []})
        return dict(all=[i], name=i, type=thm["type"], levelParams=[], value=proof)

    a, b = make(right, keep), make(keep, right)
    original = emit(d, "circle", base + [{"thm": a}, {"thm": b}])
    first = emit(d, "circle-a", base + [assumption(b), {"thm": a}])
    last = emit(d, "circle-b", base + [assumption(a), {"thm": b}])
    verify.check_kernel(first, d, "circle-check-a", digest(first), ["SplitExample.saved"])
    verify.check_kernel(last, d, "circle-check-b", digest(last), ["SplitExample.right"])
    return original, [first, last]


def main(work, d):
    d.mkdir(parents=True)
    ref = work / "toy.ndjson"
    std = work / "standard.ndjson"
    roots = ["SplitExample.join"]
    base = rows(ref)

    def project(plan, label):
        p = d / (label + "-plan.json")
        write(p, plan)
        run([verify.reader().with_name("project"), ref, p, d / label], d / (label + ".log"))
        return sorted((d / label).glob("part-*.ndjson"))

    files = project([[0], [1], [2], [3]], "positive")
    result = verify.verify(std, ref, digest(ref), roots, files, d / "good")
    require(
        result["owners"] == 4
        and [r["depends"] for r in result["pieces"]] == [[], [0], [0], [1, 2]],
        "wrong fixture edges",
    )
    # The same diamond in four separate references. Each has only its
    # actual imports, and each sealed reference may be released immediately.
    pieces = [
        (f, digest(f), ["SplitExample." + n], [f])
        for f, n in zip(files, ["first", "left", "right", "join"], strict=True)
    ]
    page_result = verify.pages(std, pieces, d / "paged")
    require(
        page_result["inventory"] == result["inventory"]
        and page_result["owners"] == result["owners"],
        "streaming changed declarations",
    )
    fixture, _ = verify.read_catalog(ref, d, "fixture-check", digest(ref), piece=True)
    require(verify.union_digest(fixture) == result["inventory"], "wrong ledger digest")
    # Derive a separate coverage reference directly from the fixture's raw
    # export, never by asking the running database for its own expected values.
    by_name = sorted(
        (json.dumps(list(k), ensure_ascii=False, separators=(",", ":")) + "\n", rec[0])
        for k, rec in fixture.items()
    )
    expected_scope = dict(
        theorem_names_sha256=sha256(
            "".join(n for n, k in by_name if k == "thm").encode()
        ).hexdigest(),
        declaration_names_sha256=sha256(
            "".join(k + " " + n for n, k in by_name).encode()
        ).hexdigest(),
        kinds={k: sum(t == k for _, t in by_name) for _, k in by_name},
    )
    verify.compare_scope(result, expected_scope)
    verify.compare_scope(page_result, expected_scope)
    # Deliberately replay first with left, with one and only one owner.
    copies = project([[0], [0, 1], [2], [3]], "repeat")
    verify.verify(
        std, ref, digest(ref), roots, copies, d / "again", {1: {("SplitExample", "first")}}
    )
    fixed = {("SplitExample", "first")}
    keep = d / "required.json"
    write(keep, [0])
    run(
        [verify.reader().with_name("project"), ref, d / "positive-plan.json", d / "instance", keep],
        d / "instance.log",
    )
    again = verify.verify(
        std,
        ref,
        digest(ref),
        roots,
        sorted((d / "instance").glob("part-*.ndjson")),
        d / "with-instances",
        fixed=fixed,
    )
    require(
        again["owners"] == 4 and [len(p["rechecked"]) for p in again["pieces"]] == [0, 1, 1, 0],
        "fixed proof was not repeated in each dependent piece",
    )
    tests = {}

    def reject(label, expected, proposed, source=ref, targets=roots, error=ValueError, **kwargs):
        try:
            verify.verify(std, source, digest(source), targets, proposed, d / label, **kwargs)
        except error as ex:
            if expected not in str(ex):
                raise
            require(not (d / label / "report.json").exists(), "failed audit has a receipt")
            tests[label] = expected
            print("REJECT", label, expected, flush=True)
            return
        raise AssertionError("accepted " + label)

    reject("instance-stub", "instance proof cut", files, fixed=fixed)
    # Mutate only import fields, leaving the full provider untouched.
    bad = rows(files[1])
    ax = next(r["axiom"] for r in bad if "axiom" in r)
    ax["type"] = 0
    reject("wrong-type", "changed assumption type", [files[0], emit(d, "type", bad), *files[2:]])
    bad = rows(files[1])
    ax = next(r["axiom"] for r in bad if "axiom" in r)
    require(ax["levelParams"], "expected a universe parameter")
    ax["levelParams"] = []
    reject(
        "wrong-universes", "changed assumption type", [files[0], emit(d, "univ", bad), *files[2:]]
    )
    bad = rows(files[1])
    obj = next(r["def"] for r in bad if "def" in r)
    obj["value"] = obj["type"]
    reject("changed-def", "changed def", [files[0], emit(d, "def", bad), *files[2:]])
    reject("missing", "missing theorem owners", files[:-1])
    reject("repeated", "duplicate theorem owner", copies)
    reject("reordered", "forward import or cycle", files[::-1])
    bad = rows(files[0])
    last = bad[-1]["thm"]
    last["value"] = last["type"]
    wrong = emit(d, "bad-proof", bad)
    reject("wrong-proof", "changed thm", [wrong, *files[1:]])
    # Also change the reference to match. The exact raw proof bytes now match,
    # so the failure must come from the Rust kernel itself.
    bad = copy.deepcopy(base)
    first = next(r["thm"] for r in bad if "thm" in r)
    first["value"] = first["type"]
    reject(
        "ill-typed",
        "assertion failed: self.def_eq",
        [wrong, *files[1:]],
        emit(d, "bad-ref", bad),
        error=RuntimeError,
    )
    bad = copy.deepcopy(base)
    i = next(i for i, r in enumerate(bad) if "thm" in r)
    bad[i] = assumption(bad[i]["thm"])
    reject("extra-axiom", "extra real axiom", files, emit(d, "bad-axiom", bad))
    bad = copy.deepcopy(base)
    bad.append(copy.deepcopy(base[-1]))
    reject("duplicate-decl", "duplicate declaration", files, emit(d, "extra", bad))
    bad = [r for r in rows(files[0]) if "def" not in r]
    reject(
        "unbound",
        "missing or forward constant",
        [emit(d, "unbound-name", bad), *files[1:]],
        error=RuntimeError,
    )
    # A legitimate name cannot be used with a different signature.
    bad = rows(std)
    next(r["axiom"] for r in bad if "axiom" in r)["type"] = 0
    amended = emit(d, "changed-propext", bad)
    primitives, _ = verify.read_catalog(std, d, "primitives", verify.STANDARD)
    changed, _ = verify.read_catalog(amended, d, "altered", digest(amended))
    full, _ = verify.read_catalog(ref, d, "fixture", digest(ref))

    def refuse(label, expected, action):
        try:
            action()
        except ValueError as ex:
            if expected not in str(ex):
                raise
            tests[label] = str(ex)[:200]
            print("REJECT", label, expected, flush=True)
            return
        raise AssertionError("accepted " + label)

    for k in ("theorem_names_sha256", "declaration_names_sha256"):
        changed_scope = dict(expected_scope)
        changed_scope[k] = "0" * 64
        refuse(
            "changed-" + k,
            "coverage mismatch " + k,
            lambda changed_scope=changed_scope: verify.compare_scope(result, changed_scope),
        )

    refuse(
        "redefined-axiom",
        "changed Lean primitive or standard axiom propext",
        lambda: verify.validate_reference(primitives, full | changed, roots),
    )
    second, _ = verify.read_catalog(files[1], d, "extra-ref", digest(files[1]))
    refuse(
        "orphan-reference",
        "unresolved or changed reference assumption",
        lambda: verify.extend({}, second),
    )
    bad = rows(files[1])
    next(r["axiom"] for r in bad if "axiom" in r)["type"] = 0
    tampered = emit(d, "page2-mutated", bad)
    deny = pieces.copy()
    deny[1] = (tampered, digest(tampered), pieces[1][2], [tampered])
    refuse(
        "bad-page-import",
        "unresolved or changed reference assumption",
        lambda: verify.pages(std, deny, d / "changed-page"),
    )
    require(not (d / "changed-page/report.json").exists(), "failed page has a proof receipt")
    original, pair = cycle(d, base)
    reject("cycle", "forward import or cycle", pair, original, ["SplitExample.right"])
    reject(
        "internal-cycle",
        "missing or forward constant",
        [original],
        original,
        ["SplitExample.right"],
        RuntimeError,
    )
    write(
        d / "controls.json",
        dict(
            positive=4,
            paged=True,
            recheck=True,
            instance_replays=2,
            cycle_halves_accepted=True,
            rejected=tests,
        ),
    )
    print("PASS controls", len(tests), flush=True)


if __name__ == "__main__":
    main(*[Path(p).resolve() for p in sys.argv[1:]])
