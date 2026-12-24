"""Plan cross-check against the independent, pre-export walk of the original objects.

Only name counts and a digest per page leave the SQLite scan. In particular
this never consumes a proposed page, receipt or kernel result.
"""

import argparse
from collections import Counter
import json
from hashlib import sha256
from pathlib import Path
import sqlite3

from budget import Turn
from compose import used_modules
from proof import key, load, PINS, INDEX, write_atomic
from plan import PLAN, SIGN, NS, ordered
from prepare import require, digest


def classify(name, by_root, private):
    """Use the declared namespace and the private module prefix separately."""
    if len(name) > 5 and tuple(name[:4]) == NS_PARTS:
        return by_root.get(name[4])
    found = set()
    for part in name:
        if isinstance(part, str) and part.startswith("SignWitness"):
            for length in range(12, len(part) + 1):
                tag = private.get(part[:length])
                if tag:
                    found.add(tag)
    if len(found) == 1:
        return found.pop()
    return None


NS_PARTS = tuple(NS.rstrip(".").split("."))


def compute(base, source, turn):
    work = base / "input"
    plan = load(work / "plan.json.gz")
    require(key(plan) == PLAN and digest(work / "index.json") == INDEX, "wrong plan")
    index = load(work / "index.json")
    rows, _ = ordered(work)
    static = {}
    by_root = {}
    private = {}
    pages = {}
    counts = Counter()
    covered = set()
    for spec in plan["pages"]:
        tag = spec["tag"]
        pages[tag] = sha256()
        for i in spec["ids"]:
            name = rows[i][1]
            require(name not in static, "duplicate assigned base name")
            static[name] = tag
        for mod in spec.get("signs", ()):
            token = SIGN.fullmatch(mod)[2]
            label = mod.split(".")[-1].removesuffix("Conclusion")
            require(token not in by_root and label not in private, "duplicate sign label")
            by_root[token] = tag
            private[label] = tag
        covered.update(used_modules(spec, index))
    require(
        len(static) == 157058 and len(by_root) == 2704 and covered == index.keys(),
        f"union covers {len(covered)} modules",
    )
    db = sqlite3.connect(source.resolve().as_uri() + "?mode=ro", uri=True)
    total = sha256()
    unresolved = []
    try:
        for i, (name, part) in enumerate(
            db.execute("SELECT name,part FROM inventory WHERE kind='thm' ORDER BY name")
        ):
            if i % 50000 == 0:
                turn.guard()
            line = (name + "\n").encode()
            total.update(line)
            n = tuple(json.loads(name))
            if part == "application":
                tag = static.pop(n)
            else:
                require(part.startswith("signs-"), "unexpected origin " + part)
                tag = classify(n, by_root, private)
            if tag is None:
                if len(unresolved) < 8:
                    unresolved.append(n)
            else:
                pages[tag].update(line)
                counts[tag] += 1
    finally:
        db.close()
    require(not unresolved, "unassigned " + str(unresolved))
    require(
        total.hexdigest() == PINS["matching"]["theorem_names_sha256"]
        and not static
        and counts.keys() == pages.keys()
        and sum(counts.values()) == PINS["matching"]["kinds"]["thm"],
        "target mismatch",
    )
    print(
        len(covered), "modules", len(pages), "pages", sum(counts.values()), "theorems", flush=True
    )
    return "".join(
        f"{tag}\t{counts[tag]}\t{pages[tag].hexdigest()}\n" for tag in sorted(pages)
    ).encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path)
    parser.add_argument("inventory", type=Path)
    args = parser.parse_args()
    base = args.base.resolve()
    data = compute(base, args.inventory, Turn(base))
    write_atomic(base / "placements.tsv", data)
    print("placement digest", sha256(data).hexdigest())


if __name__ == "__main__":
    main()
