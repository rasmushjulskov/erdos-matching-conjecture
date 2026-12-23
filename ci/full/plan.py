#!/usr/bin/env python3
"""Check the plan of the full proof without Lean, and print the jobs for GitHub Actions.

  plan.py              the plan, the sources in Git, and that proof/src holds nothing else
  plan.py --archives DIR    the downloaded archives as well
  plan.py --release    also that no release text has an unfilled field
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re

from common import META, ROOT, digest, load, require, source_path
import sources

# Files that name the state of the proof. `{{...}}` marks a value that is not known yet.
TEXTS = ("README.md", "VERIFYING.md", "REVIEW.md", "THEOREMS.md", "MAP.md", "CITATION.cff", ".zenodo.json",
         "proof/README.md", "notes/chord/paper/main.tex")
FIELD = re.compile(r"\{\{[^{}]*\}\}|NOT FINAL|still in progress")
CORES = 2       # the workflow has this many core jobs in a fixed order


def check_git(plan, root=ROOT):
    listed = set()
    for m in plan.modules:
        if m.place == "git":
            data = sources.from_git(m.name, root)
            require(len(data) == m.bytes and digest(data) == m.sha256, f"source mismatch for {m.name}")
            sources.scan(m.name, data)
            listed.add(source_path(m.name))
    base = root / "proof/src"
    found = {p.relative_to(base) for p in base.rglob("*") if p.is_file() and p.name != ".DS_Store"} if base.is_dir() else set()
    require(found <= listed, f"proof/src has {len(found - listed)} files outside the proof")
    return len(listed)


def check_texts(root=ROOT):
    for name in TEXTS:
        require((root / name).is_file(), f"missing {name}")
        found = FIELD.findall((root / name).read_text())
        require(not found, f"{name} is not finished: {found[:3]}")


def main():
    cli = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    cli.add_argument("--archives", type=Path)
    cli.add_argument("--release", action="store_true")
    cli.add_argument("--meta", type=Path, default=META)
    cli.add_argument("--root", type=Path, default=ROOT)
    args = cli.parse_args()
    require((args.meta / "plan.json").is_file(), "there is no plan: the full proof is not in this repository yet")
    plan = load(args.meta)
    require(len(plan.core) <= CORES, f"the workflow runs at most {CORES} core jobs")
    count = check_git(plan, args.root)
    if args.archives:
        for job, record in plan.archives.items():
            wanted = [m for m in plan.of(job) if m.place != "git"]
            for m, data in sources.unpack(args.archives / record["file"], record, wanted):
                require(digest(data) == m.sha256, f"source mismatch for {m.name}")
                sources.scan(m.name, data)
            count += len(wanted)
        require(count == len(plan.modules), "a source is missing")
    if args.release:
        check_texts(args.root)
    print(f"PASS {len(plan.modules)} modules in {len(plan.core)} core jobs, {len(plan.shards)} parts and the join, "
          f"{count} sources checked")
    if out := os.environ.get("GITHUB_OUTPUT"):
        with open(out, "a") as f:
            f.write(f"cores={json.dumps(plan.core)}\nparts={json.dumps(plan.shards)}\n")
            f.write("packed=" + json.dumps(sorted(plan.archives)) + "\n")


if __name__ == "__main__":
    main()
