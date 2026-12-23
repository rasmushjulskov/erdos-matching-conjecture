#!/usr/bin/env bash
# Environment of the single worker. Run from the project root through turn.py.
set -euo pipefail
export LEAN_NUM_THREADS=1 LEAN_JOBS=1 CARGO_BUILD_JOBS=1 PYTHONDONTWRITEBYTECODE=1
release="$HOME/.elan/toolchains/leanprover--lean4---v4.37.1"
if [ "$(uname -s)" = Darwin ]; then
  home="$HOME/Erdos1020-sfz9naFY"
  export LEAN_MEM_MB=12000
  export LEAN_BIN="${LEAN_BIN:-$home/toolchain/lean-4.34.1-darwin_aarch64/bin/lean}"
  paths="$home/joint/experiments/lopez3/mathpaths.txt"
else
  export LEAN_MEM_MB="${LEAN_MEM_MB:-6000}"
  export LEAN_BIN="${LEAN_BIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean}"
  paths="$HOME/.cache/erdos1020-mathlib/mathpaths.txt"
fi
if [ -z "${MATHLIB_PATHS:-}" ] && [ -f "$paths" ]; then
  export MATHLIB_PATHS="$(cat "$paths")"
fi
export MATHLIB_PATHS="${MATHLIB_PATHS:-}"
export NANODA_BIN="${NANODA_BIN:-$release/bin/nanoda_bin}"
export EXPORT_SOURCE="${EXPORT_SOURCE:-$release/src/lean/LeanExport/Basic.lean}"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$PWD/build/split-kernel/target}"
ulimit -S -s 65520 2>/dev/null || true
exec nice -n 15 "$@"
