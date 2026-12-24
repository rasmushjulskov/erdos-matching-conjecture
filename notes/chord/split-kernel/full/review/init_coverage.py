"""Check all distinct admitted references against fresh Init and report every split.

This is supplementary to the two composition readers. Both the independently
retained catalogue and a fresh export are required, even for partial tests.
No object or receipt is changed.
"""

import argparse
from collections import Counter
import gzip
from hashlib import sha256
import json
from pathlib import Path


INIT = "c3888ac0b0719d7076b43de1c01cde1e4ea59da84e169b99c6895461e97913c0"
PLAN = "b99a769c7ddf3136d25b03acfc665e8e03f97b8e77ef73097f9fcb3b7356cd0e"
HERE = Path(__file__).resolve().parent


def require(ok, message):
    if not ok:
        raise ValueError(message)


def key(value):
    blob = json.dumps(value, sort_keys=True, ensure_ascii=False, separators=(",", ":"))
    return sha256(blob.encode()).hexdigest()


def read(path, expected=None):
    raw = path.read_bytes()
    if expected is not None:
        require(sha256(raw).hexdigest() == expected, "changed " + str(path))
    return json.loads(gzip.decompress(raw) if path.suffix == ".gz" else raw)


def catalogue(fresh):
    original = (HERE / "init-544.jsonl").read_bytes()
    require(sha256(original).hexdigest() == INIT, "changed Init pin")
    require(fresh.read_bytes() == original, "fresh Init catalogue differs")
    out = {
        tuple(n): (kind, sig, body)
        for n, kind, sig, body in map(json.loads, original.splitlines())
    }
    require(len(out) == 544 and ("Nat", "xor") in out, "unexpected Init scope")
    return out


def agree(original, current):
    # Only theorems can lose their bodies in a reference export.
    return original == current or (
        original[0] == "thm" and current[0] == "axiom" and original[1] == current[1]
    )


def refusals(base):
    files = sorted([*base.rglob("split.json"), *base.rglob("*.failure.json")])
    return {str(p.relative_to(base)): sha256(p.read_bytes()).hexdigest() for p in files}


def check(base, fresh, partial):
    initial = catalogue(fresh)
    plan = read(base / "input/plan.json.gz")
    require(key(plan) == PLAN, "different plan")
    expected = {p["tag"] for p in plan["pages"]}
    seals = {}
    seen = Counter()
    proofs = set()
    for path in sorted((base / "proof").glob("*/sealed.json")):
        name = path.parent.name
        seal = read(path)
        require(
            name in expected and seal["page"] == name and seal["plan"] == PLAN,
            "foreign page",
        )
        seals[name] = key(seal)
        groups = path.parent / "split.json"
        splits = read(groups) if groups.exists() else {}
        require(key(splits) == seal["splits"], "changed split list")
        for group, info in splits.items():
            saved = path.parent / (group + ".failure.json")
            require(read(saved) == info, "different failure record")
        for parts, kind, sig, body in read(
            path.parent / "reference.json.gz", seal["reference"]
        ):
            n = tuple(parts)
            if n in initial:
                require(agree(initial[n], (kind, sig, body)), f"{name} changed {n}")
                seen[n] += 1
                if kind == "thm":
                    proofs.add(n)
    require(seals, "no sealed pages")
    if not partial:
        result = read(base / "composed.json")
        require(
            result["status"] == "COMPOSED"
            and result["missing"] == 0
            and result["plan"] == PLAN
            and result["admitted"] == key(seals)
            and seals == read(base / "pages.json.gz")
            and seals.keys() == expected
            and len(seals) == 424,
            "incomplete composition",
        )
        needed = {n for n in seen if initial[n][0] == "thm"}
        require(proofs == needed, "Init theorem only ever assumed")
    return dict(
        scope="partial" if partial else "complete",
        pages=len(seals),
        admitted=key(seals),
        init_sha256=INIT,
        distinct=len(seen),
        occurrences=sum(seen.values()),
        absent=sorted([list(n) for n in initial.keys() - seen.keys()], key=key),
        xor_pages=seen[("Nat", "xor")],
        refusals=refusals(base),
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path)
    parser.add_argument("fresh", type=Path)
    parser.add_argument("--partial", action="store_true")
    args = parser.parse_args()
    print(
        json.dumps(check(args.base, args.fresh, args.partial), sort_keys=True, indent=2)
    )
