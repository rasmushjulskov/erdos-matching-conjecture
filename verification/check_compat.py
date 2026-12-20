"""Recheck Solution.lean against DeepMind's actual hypergraph modules on Lean 4.34.1."""

import json
import os
from pathlib import Path
import re
import sys
import tempfile
from urllib.request import urlopen

from audit import AXIOMS, CASES, PINS, ROOT, check_proof, check_sources, require, sha
from kernels import run


BASE = "FormalConjecturesForMathlib/Combinatorics/"
MODULES = ["Hypergraph/Basic", "SetFamily/PropertyB", "Hypergraph/Finite"]
EXTRA = {
    BASE + "Hypergraph/Basic.lean": "b1719a6665154f31d14d7999cbe034ebf2942728d3b52b3f7f5b92cc20422e62",
    BASE + "SetFamily/PropertyB.lean": "318833034fd920b3cef2f0e466621de34660c92ee7f593156011c21b6b342934",
}
LEAN = "5045d0056413266e57c625dcd7c365b10e377c52"


def get(path):
    pin = PINS["upstream"]
    url = f"https://raw.githubusercontent.com/google-deepmind/formal-conjectures/{pin['commit']}/{path}"
    with urlopen(url, timeout=45) as response:
        data = response.read()
    require(sha(data) == (pin["sha256"] | EXTRA)[path], f"Public source drift in {path}")
    return data


def prepare(work):
    (work / "lean-toolchain").write_bytes(get("lean-toolchain"))
    manifest = json.loads(get("lake-manifest.json"))
    manifest["name"] = "MatchingCheck"
    (work / "lake-manifest.json").write_text(json.dumps(manifest))
    lake = (ROOT / "lakefile.toml").read_text().split('[[lean_lib]]\nname = "Challenge"')[0]
    lake = lake.replace('name = "mathlib"', 'name = "mathlib"\nscope = "leanprover-community"')
    lake = lake.replace("mathlib4.git", "mathlib4").replace("v4.37.1", "v4.34.1")
    (work / "lakefile.toml").write_text(lake + '[[lean_lib]]\nname = "FormalConjecturesForMathlib"\n')
    for module in MODULES:
        path = BASE + module + ".lean"
        (work / path).parent.mkdir(parents=True, exist_ok=True)
        (work / path).write_bytes(get(path))
    # Take only the f declaration. No catalogue module or open declaration ever reaches Lake.
    source = get("FormalConjectures/ErdosProblems/1020.lean").decode()
    decl, = re.findall(r"^noncomputable def f .*?\n\n", source, re.M | re.S)
    require(decl in (ROOT / "MatchingSpec.lean").read_text(), "Different definition of f")
    spec = source[:source.index("module\n")] + """module

public import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite

@[expose] public section
namespace Erdos1020

""" + decl + "end Erdos1020\n"
    (work / "MatchingSpec.lean").write_text(spec)
    (work / "Solution.lean").write_bytes(check_proof(ROOT / "Solution.lean"))
    return manifest


def check(work):
    manifest = prepare(work)
    version = run(["lean", "--version"], work).decode().strip()
    require(LEAN in version and "version 4.34.1," in version, version)
    sources = {str(f.relative_to(work)): sha(f.read_bytes()) for f in work.rglob("*.lean")}
    imports = {m for f in sources for m in re.findall(
        r"^.*?import (Mathlib\.[\w.]+)$", (work / f).read_text(), re.M)}
    print(f"{version}\nFetching pinned public dependencies and Mathlib cache.", file=sys.stderr)
    run(["lake", "exe", "cache", "get", *sorted(imports)], work)
    run(["lake", "build"], work)
    for package in manifest["packages"]:
        path = work / ".lake/packages" / package["name"]
        require(run(["git", "rev-parse", "HEAD"], path).decode().strip() == package["rev"],
                f"Unexpected revision of {package['name']}")
    (work / "Inspect.lean").write_text("module\nimport Solution\n" + "".join(
        f"#print axioms {name}\n" for name in CASES))
    output = run(["lake", "env", "lean", "-j1", "-M4000", "Inspect.lean"], work).decode()
    axioms = {}
    for name in CASES:
        found, = re.findall(rf"^'{re.escape(name)}' depends on axioms: \[(.*?)\]$", output, re.M)
        axioms[name] = found.split(", ")
        require(set(axioms[name]) <= set(AXIOMS), f"Forbidden axioms for {name}")
    modules = [(BASE + name).replace("/", ".") for name in MODULES] + ["MatchingSpec", "Solution"]
    replay = run(["lake", "env", "leanchecker", "-v", *modules], work).decode().splitlines()
    require(all(f"replaying {name}" in replay for name in modules), "Incomplete module replay")
    mathlib, = [pkg["rev"] for pkg in manifest["packages"] if pkg["name"] == "mathlib"]
    return {"target": "upstream compatibility of the two cases only", "lean": version, "mathlib": mathlib,
            "upstream": PINS["upstream"]["commit"], "sources": sources, "axioms": axioms,
            "replayed_modules": modules, "runner_sha256": sha(Path(__file__).read_bytes())}


if __name__ == "__main__":
    os.setpriority(os.PRIO_PROCESS, 0, max(15, os.getpriority(os.PRIO_PROCESS, 0)))
    for key in ("ELAN_TOOLCHAIN", "LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE_PACKAGES_DIR"):
        os.environ.pop(key, None)
    os.environ.update(LEAN_NUM_THREADS="1", LEAN_MEM_MB="4000", MATHLIB_NO_CACHE_ON_UPDATE="1",
                      GIT_TERMINAL_PROMPT="0")
    check_sources()
    (ROOT / "build").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT / "build", prefix="upstream-") as directory:
        print(json.dumps(check(Path(directory)), indent=2))
