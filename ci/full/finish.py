#!/usr/bin/env python3
"""The last step: all receipts together, the closed theorem, its axioms and the official statement.

  finish.py --mathlib DIR --objects DIR --formal-conjectures DIR --out FILE
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from common import AXIOMS, META, ROOT, closure, filehash, load, require
import check

CLOSED = "FC9097.Erdos1020.proved"
OFFICIAL = "FC9097.Erdos1020.erdos_1020_statement"


def union(plan, receipts):
    """Every module was checked once, from the pinned source, over the objects that its makers report."""
    require(set(receipts) == {m.job for m in plan.modules}, "a job is missing or unknown")
    require(len({json.dumps(r["tools"], sort_keys=True) for r, _ in receipts.values()}) == 1,
            "the jobs used different versions of Lean or Mathlib")
    made = {}
    for m in plan.modules:
        r = receipts[m.job][0]
        row = r["modules"].get(m.name)
        require(row is not None and row["source"] == m.sha256, f"{m.name} was not checked from its pinned source")
        made[m.name] = row["objects"]
    for job, (r, _) in receipts.items():
        own = {m.name for m in plan.of(job)}
        require(set(r["modules"]) == own, f"{job} reports other modules")
        require(set(r["used"]) == closure(plan.modules, own) - own, f"{job} used other modules than planned")
        for name, digests in r["used"].items():
            require(made[name] == digests, f"{job} used another object of {name}")
    return made


def walk(plan, prop="Erdos1020.Problem"):
    """All project modules are present, none declares an axiom or an opaque constant, and the theorem is closed."""
    allowed = ", ".join(f"`{a}" for a in AXIOMS)
    return f"""import Lean
import {plan.root}
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem closed_check : {prop} := {plan.theorem}

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let mut want : NameSet := {{}}
  for n in (include_str "modules.txt").splitOn "\\n" do
    unless n.isEmpty do want := want.insert n.toName
  let mut found : Nat := 0
  let mut count : Nat := 0
  for (name, data) in env.header.moduleNames.zip env.header.moduleData do
    if name.getRoot == `EMC || name.getRoot == `Erdos1020General then
      unless want.contains name do throwError "unlisted project module {{name}}"
      found := found + 1
      for c in data.constants do
        count := count + 1
        match c with
        | .axiomInfo _ => throwError "axiom {{c.name}} in {{name}}"
        | .opaqueInfo _ => throwError "opaque constant {{c.name}} in {{name}}"
        | _ => pure ()
  unless found == {len(plan.modules)} do throwError "found {{found}} project modules"
  let some info := env.find? `{plan.theorem} | throwError "missing theorem"
  unless info.type == .const `{prop} [] do throwError "the theorem has a hypothesis"
  let axs ← collectAxioms `{plan.theorem}
  for a in axs do unless [{allowed}].contains a do throwError "axiom {{a}}"
  IO.println s!"CLOSED {{found}} modules, {{count}} declarations, axioms {{axs.qsort (·.toString < ·.toString)}}"
"""


def official(plan, premise="", proof=None):
    """`Statement.lean` over the finished proof. The older conditional theorem in it is left out."""
    source = (ROOT / "notes/chord/upstream/Statement.lean").read_text()
    head = "import Erdos1020General.DyadStatement\n"
    old = re.search(r"\ntheorem FC9097\.confirm .*?\n\n", source, re.S)
    require(source.count(head) == 1 and old and source.count("#print axioms FC9097.confirm\n") == 1,
            "Statement.lean changed its form")
    source = source.replace(old[0], "\n").replace("#print axioms FC9097.confirm\n", "")
    return source.replace(head, f"import {plan.root}\n") + f"""
theorem {CLOSED}{premise} : {OFFICIAL} :=
  {proof or plan.theorem}

#check @{CLOSED}
#print axioms {CLOSED}
"""


def statement(text, conjectures, tmp, env, lean, checker, lib, limit):
    """Compile the pinned upstream files and the linked theorem in one environment, then replay it."""
    sys.path.insert(0, str(ROOT / "notes/chord/upstream"))
    import compare
    libs = [Path(p).resolve() for p in env["MATHLIB_PATHS"].split(os.pathsep)]
    cached = next(p for p in libs if (p / "Mathlib/Init.olean").exists())
    src, out = tmp / "official", tmp / "official-lib"
    out.mkdir()
    compare.copy(cached.parents[3], compare.MATH, src, compare.MATH_HASH)
    for name, pin in compare.UPSTREAM.items():
        compare.copy(conjectures, name, src, pin)
    (src / "FormalConjecturesUtil.lean").write_text(compare.SHIM)
    (src / "Official.lean").write_text(text)
    compare.overlay(cached, out)
    env = dict(env, LEAN_PATH=os.pathsep.join(map(str, (out, lib, *libs))))
    files = list(compare.UPSTREAM)
    report = ""
    for name in [compare.MATH, *files[:-1], "FormalConjecturesUtil.lean", files[-1], "Official.lean"]:
        target = (out / name).with_suffix(".olean")
        target.parent.mkdir(exist_ok=True, parents=True)
        # The upstream file states the open problem with `sorry`. Only its statement is copied.
        report = run([lean, "-j1", f"-M{limit}", "-s131072", "-R", src, "-o", target, src / name], env,
                     sorry=name == files[-1])
    replay = run([checker, "-v", "Official"], env)
    require("replaying Official" in replay.splitlines(), "no replay of the linked theorem")
    require(f"{CLOSED} : {OFFICIAL}" in report, "the linked theorem has another type")
    rows = " ".join(report.split())
    found = re.findall(rf"'{re.escape(CLOSED)}' depends on axioms: \[(.*?)\]", rows)
    require(len(found) == 1 and {a.strip() for a in found[0].split(",")} <= set(AXIOMS), "other axioms")
    return found[0]


def readable(tmp, env, lean, checker, limit):
    """`proof/Statements.lean` writes out the results in full, for readers. It must compile over the same objects."""
    src = ROOT / "proof"
    (tmp / "readable").mkdir()
    env = dict(env, LEAN_PATH=os.pathsep.join([str(tmp / "readable"), env["LEAN_PATH"]]))
    text = run([lean, "-j1", f"-M{limit}", "-s131072", "-R", src, "-o", tmp / "readable/Statements.olean",
                src / "Statements.lean"], env)
    require("replaying Statements" in run([checker, "-v", "Statements"], env).splitlines(), "no replay of Statements")
    want = re.findall(r"^#print axioms (\S+)$", (src / "Statements.lean").read_text(), re.M)
    return check_axioms(want, text)


def check_axioms(want, text):
    found = dict(re.findall(r"'(\S+)' depends on axioms: \[(.*?)\]", " ".join(text.split())))
    require(want and list(found) == want, "missing axiom reports")
    for name, axioms in found.items():
        require({a.strip() for a in axioms.split(",")} <= set(AXIOMS), f"{name} uses {axioms}")
    return want


def run(command, env, sorry=False):
    r = subprocess.run(command, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    require(r.returncode == 0, r.stdout[-4000:])
    require(sorry or not check.SORRY.search(r.stdout), "sorry in the output")
    return r.stdout


def main():
    cli = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    cli.add_argument("--mathlib", type=Path, required=True)
    cli.add_argument("--objects", type=Path, required=True)
    cli.add_argument("--formal-conjectures", type=Path, required=True)
    cli.add_argument("--out", type=Path, required=True)
    cli.add_argument("--meta", type=Path, default=META)
    # Lean counts the mapped object files too. Those the system can drop, so the limit is above the memory of the runner.
    cli.add_argument("--memory-mb", type=int, default=24000)
    args = cli.parse_args()
    plan, plan_hash = load(args.meta), filehash(args.meta / "plan.json")
    receipts = check.read_receipts(args.objects, plan_hash)
    made = union(plan, receipts)
    print(f"PASS {len(receipts)} jobs report {len(made)} modules, each once and over the same objects", flush=True)
    env, lean, checker, identity = check.tools(args.mathlib)
    with tempfile.TemporaryDirectory(dir=args.objects) as tmp:
        tmp = Path(tmp).resolve()
        lib = tmp / "lib"
        lib.mkdir()
        check.link(receipts, {m.name for m in plan.modules}, plan, lib, identity)
        libraries = check.merge(env["MATHLIB_PATHS"], tmp / "mathlib", Path(lean).resolve().parents[1] / "lib/lean",
                                META / "mathlib-objects.tsv")
        local = dict(env, LEAN_PATH=os.pathsep.join([str(lib), str(libraries)]))
        (tmp / "modules.txt").write_text("".join(m.name + "\n" for m in plan.modules))
        (tmp / "Walk.lean").write_text(walk(plan))
        text = run([lean, "-j1", f"-M{args.memory_mb}", "-s131072", tmp / "Walk.lean"], local)
        closed = [r for r in text.splitlines() if r.startswith("CLOSED ")]
        require(len(closed) == 1, "no result of the axiom walk")
        print("PASS", closed[0], flush=True)
        names = readable(tmp, local, lean, checker, args.memory_mb)
        print("PASS", ", ".join(names), flush=True)
        axioms = statement(official(plan), args.formal_conjectures, tmp, env, lean, checker, lib, args.memory_mb)
    total = sum(r["build_s"] + r["replay_s"] for x, _ in receipts.values() for r in x["modules"].values())
    args.out.write_text(json.dumps(dict(
        status="PASS", theorem=CLOSED, statement=OFFICIAL, axioms=axioms, plan=plan_hash, tools=identity,
        receipts={job: filehash(root.parent / "receipt.json") for job, (_, root) in sorted(receipts.items())},
        also=names, modules=len(made), jobs=len(receipts), walk=closed[0], module_hours=round(total / 3600, 1),
        peak_mb=max(r["peak_mb"] for x, _ in receipts.values() for r in x["modules"].values())), indent=2) + "\n")
    print(f"PASS {CLOSED} : {OFFICIAL}, axioms [{axioms}]")


if __name__ == "__main__":
    main()
