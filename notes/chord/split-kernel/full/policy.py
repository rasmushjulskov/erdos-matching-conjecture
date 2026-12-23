"""Reproduce the global instance scope, including the imported libraries."""

from pathlib import Path
import sys
import json

from budget import Turn
from prepare import HERE, digest, check_inputs, lean_env, require, write
from proof import INDEX, PINS, load
from writer import lines


def establish(work, turn):
    require(digest(work / "index.json") == INDEX, "wrong source and object pins")
    index = load(work / "index.json")
    mods = (work / "modules").read_text().splitlines()
    text = (
        "".join("import " + m + "\n" for m in ["Lean", *mods])
        + (HERE / "Instances.lean.inc").read_text()
    )
    text = text.replace(
        "  for m in env.header.moduleNames do\n",
        '  for m in env.header.moduleNames do\n    IO.println s!"scope {m}"\n',
    )
    (work / "Policy.lean").write_text(text)
    lean, env = lean_env(work)
    log = work / "policy.log"
    cost = turn.run([*lean, "Policy.lean"], log, cwd=work, env=env)
    data = log.read_text().splitlines()
    registrations = {tuple(json.loads(x[7:])) for x in data if x.startswith("policy ")}
    scope = sorted(s[6:] for s in data if s.startswith("scope "))
    used = check_inputs(work, log, index)
    require(set(mods) <= set(used) and len(used) == 3442, "wrong project base")
    require(set(used) == set(index).intersection(scope), "module scope mismatch")
    require(len(scope) == len(set(scope)) and "Init" in scope, "bad global scope")
    fixed = sorted(registrations, key=lambda x: json.dumps(x, ensure_ascii=False))
    write(work / "instances.json", fixed)
    require(digest(work / "instances.json") == PINS["instances"], "changed instance registrations")
    lines(work / "scope", scope)
    print(
        "instance scope",
        len(scope),
        len(used),
        len(fixed),
        digest(work / "scope"),
        cost,
        flush=True,
    )


if __name__ == "__main__":
    base = Path(sys.argv[1]).resolve()
    establish(base / "input", Turn(base))
