#!/usr/bin/env bash
# Portable local Lean 4.34.1 + Mathlib (d13f23b7) build/check/replay wrapper.
# Uses elan and the Mathlib cache installed by ci/install-lean.sh.
#
# Usage:
#   ./scripts/lean.sh info
#   ./scripts/lean.sh incremental [Module.Name ...]  # defaults to the induction targets
#   ./scripts/lean.sh build  src/Erdos1020General/Definitions.lean
#   ./scripts/lean.sh check  src/Erdos1020General/Definitions.lean [--allow-sorry]
#   ./scripts/lean.sh replay Erdos1020General.Definitions  # or src/Erdos1020General/Definitions.lean
set -euo pipefail

REPO="$(cd "$(dirname "$0")/.." && pwd)"
BUILD_DIR="${LEAN_BUILD_DIR:-$REPO/build/lib/lean}"

OS="$(uname -s)"

# Local development on macOS. Explicit budgets, including the pre-push check, win.
if [ "$OS" = Darwin ]; then
  export LEAN_MEM_MB="${LEAN_MEM_MB:-12000}"
fi

# 1. Resolve lean / leanchecker binaries
if [ -z "${LEAN_BIN:-}" ]; then
  if [ -x "$HOME/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean" ]; then
    LEAN_BIN="$HOME/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean"
    CHECKER_BIN="${CHECKER_BIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.34.1/bin/leanchecker}"
  else
    LEAN_BIN="$(command -v lean || true)"
    CHECKER_BIN="${CHECKER_BIN:-$(command -v leanchecker || true)}"
  fi
fi
CHECKER_BIN="${CHECKER_BIN:-$(dirname "$LEAN_BIN")/leanchecker}"

if [ -z "$LEAN_BIN" ] || [ ! -x "$LEAN_BIN" ]; then
  echo "error: Lean 4.34.1 binary not found. Set LEAN_BIN or install leanprover/lean4:v4.34.1 via elan." >&2
  exit 1
fi

# 2. Resolve Mathlib (d13f23b7) LEAN_PATH entries
if [ -z "${MATHLIB_PATHS:-}" ]; then
  if [ -n "${MATHPATHS_FILE:-}" ] && [ -f "$MATHPATHS_FILE" ]; then
    MATHLIB_PATHS="$(cat "$MATHPATHS_FILE")"
  elif [ -f "$HOME/.cache/erdos1020-mathlib/mathpaths.txt" ]; then
    MATHLIB_PATHS="$(cat "$HOME/.cache/erdos1020-mathlib/mathpaths.txt")"
  elif [ -d "$HOME/.cache/erdos1020-mathlib/mathlib4/.lake/build/lib/lean" ]; then
    MROOT="$HOME/.cache/erdos1020-mathlib/mathlib4"
    TROOT="$(cd "$(dirname "$LEAN_BIN")/.." && pwd)"
    PARTS=()
    for pkg in "$MROOT/.lake/packages"/*/.lake/build/lib/lean; do
      [ -d "$pkg" ] && PARTS+=("$pkg")
    done
    PARTS+=("$MROOT/.lake/build/lib/lean" "$TROOT/lib/lean")
    MATHLIB_PATHS="$(IFS=:; echo "${PARTS[*]}")"
  else
    echo "error: Mathlib d13f23b7 cache not found. Set MATHLIB_PATHS or MATHPATHS_FILE." >&2
    exit 1
  fi
fi

if [ "${1:-}" = incremental ]; then
  shift
  cd "$REPO"
  export LEAN_BIN CHECKER_BIN MATHLIB_PATHS LEAN_NUM_THREADS=1 LEAN_MEM_MB="${LEAN_MEM_MB:-4000}"
  unset LEAN_BUILD_DIR LEAN_PATH LEAN_SRC_PATH
  exec nice -n 15 python3 -u scripts/lean_incremental.py "$@"
fi

mkdir -p "$BUILD_DIR"
export LEAN_PATH="$BUILD_DIR:$MATHLIB_PATHS"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
unset LEAN_SRC_PATH

MEM_MB="${LEAN_MEM_MB:-6000}"

do_build() {
  local file="$1"
  local rel="${file#src/}"
  local mod_path="${rel%.lean}.olean"
  local out="$BUILD_DIR/$mod_path"
  mkdir -p "$(dirname "$out")"
  ulimit -S -s 65520 2>/dev/null || true
  "$LEAN_BIN" -j1 -M"$MEM_MB" -s131072 -R "$REPO/src" -o "$out" "$REPO/$file"
}

do_hygiene() {
  local file="$1"
  local allow_sorry="$2"
  python3 - "$REPO/$file" "$allow_sorry" <<'PY'
import re, sys
path, allow_sorry = sys.argv[1], sys.argv[2] == "1"
src = open(path, encoding="utf-8").read()
# Strip Lean block comments /- ... -/ (nested-safe) and line comments -- ... and string literals
out, i, n, depth = [], 0, len(src), 0
while i < n:
    if depth == 0 and src[i:i+2] == "--":
        j = src.find("\n", i)
        i = n if j == -1 else j
    elif src[i:i+2] == "/-":
        depth += 1
        i += 2
    elif depth > 0 and src[i:i+2] == "-/":
        depth -= 1
        i += 2
    elif depth == 0 and src[i] == '"':
        i += 1
        while i < n and src[i] != '"':
            i += 2 if src[i] == "\\" else 1
        i += 1
        out.append('""')
    elif depth == 0:
        out.append(src[i])
        i += 1
    else:
        i += 1
code = "".join(out)
banned = [
    r"\baxiom\b", r"\badmit\b", r"\bsorryAx\b", r"\bimplemented_by\b",
    r"\bcsimp\b", r"\bextern\b", r"@\[export\]", r"\bunsafe\b", r"\bpartial\b",
    r"\bopaque\b", r"\bnative_decide\b", r"\binclude_str\b",
    r"\bLean\.ofReduceBool\b", r"\btrustCompiler\b", r"\bdebug\.",
]
if not allow_sorry:
    banned.append(r"\bsorry\b")
hits = []
for pat in banned:
    for m in re.finditer(pat, code):
        ln = code[:m.start()].count("\n") + 1
        hits.append(f"{path}:{ln}: forbidden token `{m.group(0)}`")
if hits:
    print("HYGIENE FAIL:\n" + "\n".join(hits), file=sys.stderr)
    sys.exit(1)
print(f"HYGIENE PASS: {path}")
PY
}

cmd="${1:-}"
shift || true

case "$cmd" in
  info)
    echo "OS:          $OS ($(uname -m))"
    echo "LEAN_BIN:    $LEAN_BIN"
    echo "VERSION:     $("$LEAN_BIN" --version)"
    echo "CHECKER_BIN: $CHECKER_BIN"
    echo "LEAN_MEM_MB: $MEM_MB"
    echo "BUILD_DIR:   $BUILD_DIR"
    ;;
  build)
    do_build "$1"
    ;;
  check)
    file="$1"
    allow_sorry=0
    if [ "${2:-}" = "--allow-sorry" ]; then
      allow_sorry=1
    fi
    do_hygiene "$file" "$allow_sorry"
    do_build "$file"
    echo "BUILD PASS:   $file"
    ;;
  inspect)
    do_hygiene "$1" 0 >&2
    ulimit -S -s 65520 2>/dev/null || true
    exec "$LEAN_BIN" -j1 -M"$MEM_MB" -s131072 "$1"
    ;;
  replay)
    mod="$1"
    if [[ "$mod" == src/*.lean ]]; then
      mod="${mod#src/}"
      mod="${mod%.lean}"
      mod="${mod//\//.}"
    fi
    ulimit -S -s 65520 2>/dev/null || true
    # leanchecker starts `lean` by name, so the pinned toolchain must be on PATH.
    PATH="$(dirname "$LEAN_BIN"):$PATH" exec "$CHECKER_BIN" -v "$mod"
    ;;
  *)
    echo "Usage: $0 {info | incremental [--help] [Module.Name ...] | build <src/Path.lean> | check <src/Path.lean> [--allow-sorry] | inspect <Path.lean> | replay <Module.Name>}" >&2
    exit 2
    ;;
esac
