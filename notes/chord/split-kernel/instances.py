"""Extract and pin instance-valued theorems before making any cuts."""

from pathlib import Path
import json
import sys
from prepare import CLOSURE, HERE, PILOTS, digest, check_inputs, lean_env, require, write
from bounded import MOD, EXTREMES
from bridges import MORE, LEGACY
from meter import run


def generate(work):
    mods = [MOD + "SignWitness" + k + s + "Conclusion" for _, k, s in PILOTS + EXTREMES + MORE]
    mods += [MOD + "StampSlots4148", MOD + "SignWitness" + "".join(LEGACY) + "Conclusion"]
    collect(work, mods)


def collect(work, mods):
    index = json.loads((work / "index.json").read_text())
    require(set(mods) <= set(index), "unknown instance imports")
    text = (
        "".join("import " + m + "\n" for m in ["Lean", *mods])
        + (HERE / "Instances.lean.inc").read_text()
    )
    (work / "Instances.lean").write_text(text)
    lean, env = lean_env(work)
    log = work / "instances.log"
    cost = run([*lean, "Instances.lean"], log, env=env, cwd=work)
    recs = log.read_text().splitlines()
    require(
        not any("panic" in line.lower() or "error:" in line.lower() for line in recs),
        "instance query failed",
    )
    names = {tuple(json.loads(line[7:])) for line in recs if line.startswith("policy ")}
    require(
        ("Nat", "instNeZeroSucc") in names and ("Rat", "instIsStrictOrderedRing") in names,
        "missing known instances",
    )
    ordered = sorted(names, key=lambda x: json.dumps(x, ensure_ascii=False))
    used = check_inputs(work, log, index)
    require(set(mods) <= set(used), "instance scope incomplete")
    write(work / "instances.json", ordered)
    report = dict(
        closure=CLOSURE,
        registrations=len(ordered),
        modules=len(used),
        query=digest(work / "Instances.lean"),
        cost=cost,
        sha256=digest(work / "instances.json"),
    )
    write(work / "instance-scope.json", report)
    print("instance scope", report, flush=True)


if __name__ == "__main__":
    generate(Path(sys.argv[1]).resolve())
