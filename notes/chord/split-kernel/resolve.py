"""Recompute the assembly cache keys from the exact sources, toolchain and imports.

Many store entries for one module are normal: retain exactly one complete
dependency tree. This uses only the reader in Lean, never the assembly drivers.
"""

from hashlib import sha256
import json
from pathlib import Path
import sys
from prepare import CLOSURE, HERE, RECEIPT, check_inputs, digest, lean_env, require, write
from meter import run


def key(*parts):
    return sha256(json.dumps(parts, sort_keys=True).encode()).hexdigest()


def headers(work, files):
    out = work / "headers.jsonl"
    paths = work / "objects.txt"
    paths.write_text("".join(f"{p}\n" for p in files))
    lean, env = lean_env(work)
    with out.open("wb") as f:
        cost = run(
            [*lean, "--run", HERE / "Headers.lean", paths],
            work / "headers.log",
            out=f,
            cwd=work,
            env=env,
        )
    write(work / "header-cost.json", cost)
    print("object header pass", cost, flush=True)
    return [json.loads(line) for line in out.read_text().splitlines()]


def resolve(pinned, assembly, work):
    work.mkdir(parents=True, exist_ok=True)
    receipt = assembly / "runs/20261223-052204-low65.json"
    require(
        digest(receipt) == RECEIPT and digest(receipt.with_suffix(".closure")) == CLOSURE,
        "wrong run",
    )
    context = json.loads(receipt.read_bytes())["toolchain"]
    table = {
        m: h
        for h, m in (s.split() for s in receipt.with_suffix(".closure").read_text().splitlines())
    }
    index = json.loads((pinned / "index.json").read_bytes())
    require(index.keys() == table.keys(), "missing modules")
    paths = []
    records = {}
    choices = {}
    for m, e in index.items():
        require(e["source"] == table[m], "source pin")
        choices[m] = [e["token"], *e.get("ambiguous", [])]
        for t in choices[m]:
            parent = assembly / e["store"] / t[:2] / t
            s = json.loads((parent / "seal.json").read_bytes())
            require(
                t == s["token"] and m == s["module"] and s["result"] == key(t, s["files"]),
                "bad seal " + m,
            )
            require(t not in records, "token collision")
            records[t] = dict(
                module=m,
                token=t,
                result=s["result"],
                files=s["files"],
                store=e["store"],
                source=table[m],
            )
            paths.append(parent / "object.olean")
    deps = headers(work, paths)
    for row, imports in zip(records.values(), deps, strict=True):
        row["imports"] = imports
    chosen = {}
    active = set()

    def choose(m):
        if m not in chosen:
            require(m not in active, "import cycle " + m)
            active.add(m)
            valid = []
            for t in choices[m]:
                r = records[t]
                if not set(r["imports"]) <= table.keys():
                    continue
                parents = [choose(p)["result"] for p in r["imports"]]
                wanted = key(context, m, table[m], parents)
                # Several cache keys can carry identical object bytes. In that case
                # their imports are identical, but only one key belongs to this run.
                if t == wanted:
                    valid.append(r)
                else:
                    file = assembly / r["store"] / wanted[:2] / wanted / "seal.json"
                    if file.exists():
                        hit = json.loads(file.read_bytes())
                        if hit["module"] == m and hit["files"] == r["files"]:
                            require(
                                hit["token"] == wanted
                                and hit["result"] == key(wanted, hit["files"]),
                                "bad sibling seal",
                            )
                            valid.append(dict(r, token=wanted, result=hit["result"]))
            require(len(valid) == 1, f"{m}: expected one token, found {len(valid)}")
            chosen[m] = valid[0]
            active.remove(m)
        return chosen[m]

    choose("Erdos1020General.StampTheorem")
    require(chosen.keys() == table.keys(), f"{len(table) - len(chosen)} unreachable modules")
    for row in chosen.values():
        for ext, sha in row["files"].items():
            t = row["token"]
            src = assembly / row["store"] / t[:2] / t / ("object" + ext)
            dst = (work / "lib").joinpath(*row["module"].split(".")).with_suffix(ext)
            require(src.is_file() and not src.is_symlink(), "missing object")
            dst.parent.mkdir(exist_ok=True, parents=True)
            if dst.is_symlink():
                require(dst.resolve() == src, "different local view")
            else:
                dst.symlink_to(src)
    # Check every byte of the objects used in the pilot. Other modules are an
    # inventory only until their own byte checks are run at export time.
    used = check_inputs(work, pinned / "pilots.log", chosen)
    before = json.loads((pinned / "pilots.used.json").read_bytes())
    require(
        set(used) == before.keys() and all(chosen[m]["files"] == before[m]["files"] for m in used),
        "changed pilot",
    )
    write(work / "index.json", chosen)
    print(
        "PASS",
        len(chosen),
        "source and import keys,",
        len(used),
        "pilot objects matched",
        flush=True,
    )


if __name__ == "__main__":
    resolve(*[Path(v).resolve() for v in sys.argv[1:]])
