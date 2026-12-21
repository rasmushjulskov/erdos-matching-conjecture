#!/usr/bin/env python3
"""Run a repository command with the same checked dependencies as the core audit."""
import argparse
import json
import os
from pathlib import Path
import runpy
import sys

ROOT = Path(__file__).resolve().parents[1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mathlib", type=Path)
    parser.add_argument("command", nargs=argparse.REMAINDER, help="omit for a preflight only")
    args = parser.parse_args()
    core = runpy.run_path(str(ROOT / "ci/verify-lean-core.py"))
    meta = json.loads((ROOT / "meta/lean-closure.json").read_bytes())
    env, _, _, version, rev = core["prepare_environment"](meta, args.mathlib.resolve())
    ordered = core["verify_source_hashes"](meta)
    core["verify_roots_cover_all_modules"](ordered, meta["roots"])
    print(f"PASS {version}, Mathlib {rev}, {len(ordered)} project source digests",
          file=sys.stderr, flush=True)
    if args.command:
        env.update(PYTHONDONTWRITEBYTECODE="1", PYTHON=sys.executable)
        os.execvpe(args.command[0], args.command, env)


if __name__ == "__main__":
    main()
