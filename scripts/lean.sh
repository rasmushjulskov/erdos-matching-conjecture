#!/usr/bin/env bash
# Portable Lean build/check/replay wrapper (zero host-specific paths).
# Resolves Lean from LEAN_BIN or elan, and Mathlib from ERDOS1020_MATHLIB_ROOT,
# MATHLIB_PATHS, or ~/.cache/erdos1020-mathlib/mathlib4.
#
# Usage:
#   ./scripts/lean.sh info
#   ./scripts/lean.sh build  src/Erdos1020General/Definitions.lean
#   ./scripts/lean.sh check  src/Erdos1020General/Definitions.lean
#   ./scripts/lean.sh replay Erdos1020General.Definitions
set -euo pipefail

REPO="$(cd "$(dirname "$0")/.." && pwd)"
TOOLCHAIN="$(tr -d '[:space:]' < "$REPO/lean-toolchain")"
BUILD_DIR="$REPO/build/lib/lean"
mkdir -p "$BUILD_DIR"

export PATH="$HOME/.elan/bin:$PATH"

if [ -z "${LEAN_BIN:-}" ]; then
  SLUG="${TOOLCHAIN//\//--}"
  SLUG="${SLUG//:/---}"
  if [ -x "$HOME/.elan/toolchains/$SLUG/bin/lean" ]; then
    LEAN_BIN="$HOME/.elan/toolchains/$SLUG/bin/lean"
    CHECKER_BIN="${CHECKER_BIN:-$HOME/.elan/toolchains/$SLUG/bin/leanchecker}"
  else
    LEAN_BIN="$(command -v lean || true)"
    CHECKER_BIN="${CHECKER_BIN:-$(command -v leanchecker || true)}"
  fi
fi
CHECKER_BIN="${CHECKER_BIN:-$(dirname "$LEAN_BIN")/leanchecker}"

if [ -z "$LEAN_BIN" ] || [ ! -x "$LEAN_BIN" ]; then
  echo "error: Lean binary for $TOOLCHAIN not found. Run bash ci/install-lean.sh <mathlib-dir>." >&2
  exit 1
fi

if [ -z "${MATHLIB_PATHS:-}" ]; then
  MROOT="${ERDOS1020_MATHLIB_ROOT:-$HOME/.cache/erdos1020-mathlib/mathlib4}"
  if [ ! -d "$MROOT/.lake/build/lib/lean" ] && [ ! -d "$MROOT/.lake/build/lib" ]; then
    echo "error: Mathlib build not found at $MROOT. Set ERDOS1020_MATHLIB_ROOT or run ci/install-lean.sh." >&2
    exit 1
  fi
  TROOT="$(cd "$(dirname "$LEAN_BIN")/.." && pwd)"
  PARTS=()
  for pkg in "$MROOT/.lake/packages"/*/.lake/build/lib/lean "$MROOT/.lake/packages"/*/.lake/build/lib; do
    [ -d "$pkg" ] && PARTS+=("$pkg")
  done
  if [ -d "$MROOT/.lake/build/lib/lean" ]; then
    PARTS+=("$MROOT/.lake/build/lib/lean")
  else
    PARTS+=("$MROOT/.lake/build/lib")
  fi
  PARTS+=("$TROOT/lib/lean")
  MATHLIB_PATHS="$(IFS=:; echo "${PARTS[*]}")"
fi

export LEAN_PATH="$BUILD_DIR:$MATHLIB_PATHS"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
unset LEAN_SRC_PATH

MEM_MB="${LEAN_MEM_MB:-4000}"

do_build() {
  local file="$1"
  local rel="${file#src/}"
  local mod_path="${rel%.lean}.olean"
  local out="$BUILD_DIR/$mod_path"
  mkdir -p "$(dirname "$out")"
  ulimit -S -s 65520 2>/dev/null || true
  "$LEAN_BIN" -j1 -M"$MEM_MB" -s131072 -R "$REPO/src" -o "$out" "$REPO/$file"
}

cmd="${1:-}"
shift || true

case "$cmd" in
  info)
    echo "TOOLCHAIN:   $TOOLCHAIN"
    echo "LEAN_BIN:    $LEAN_BIN"
    echo "VERSION:     $("$LEAN_BIN" --version)"
    echo "CHECKER_BIN: $CHECKER_BIN"
    echo "BUILD_DIR:   $BUILD_DIR"
    ;;
  build)
    do_build "$1"
    ;;
  check)
    python3 -B "$REPO/scripts/lean_scan.py" --file "$REPO/$1"
    do_build "$1"
    echo "BUILD PASS:   $1"
    ;;
  replay)
    mod="$1"
    if [[ "$mod" == src/*.lean ]]; then
      mod="${mod#src/}"
      mod="${mod%.lean}"
      mod="${mod//\//.}"
    fi
    ulimit -S -s 65520 2>/dev/null || true
    exec "$CHECKER_BIN" -v "$mod"
    ;;
  *)
    echo "Usage: $0 {info | build <src/Path.lean> | check <src/Path.lean> | replay <Module.Name>}" >&2
    exit 2
    ;;
esac
