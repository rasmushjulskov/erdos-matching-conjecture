#!/usr/bin/env bash
# Install the pinned Lean toolchain and targeted Mathlib revision for the Lean proof
# core (`meta/lean-closure.json` + `meta/mathlib-modules.txt`).
#
# Trust note:
# - The elan installer script URL and SHA-256, Lean version/commit, and Mathlib git
#   commit are pinned and verified before use.
# - Prebuilt Mathlib .olean files are fetched via Mathlib's official `lake exe cache`
#   (and reused in CI via actions/cache keyed on toolchain + module list + closure
#   manifest); project .olean files (`EMC.*`, `Erdos1020General.*`) are NEVER cached
#   and are always compiled from scratch outside the Mathlib tree.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
MATHLIB_DIR="${1:?usage: install-lean.sh <mathlib-dir>}"

ELAN_INIT_COMMIT="a39a93da45933cf1244b1cda1a300b5804366a15"
ELAN_INIT_SHA256="4e745b036b1b79a11c88efd607032cf10bf81ed51eada7a8428078975cb26727"
ELAN_INIT_URL="https://raw.githubusercontent.com/leanprover/elan/${ELAN_INIT_COMMIT}/elan-init.sh"

read -r TOOLCHAIN EXPECTED_LEAN EXPECTED_COMMIT MATHLIB_REV < <(
  python3 -B -c "
import json, sys
m = json.load(open(sys.argv[1]))
print(m['toolchain'], m['lean'], m['lean_commit'], m['mathlib'])
" "$ROOT/meta/lean-closure.json"
)

export PATH="$HOME/.elan/bin:$PATH"
if ! command -v elan >/dev/null 2>&1; then
  TMP_ELAN="$(mktemp)"
  trap 'rm -f "$TMP_ELAN"' EXIT
  curl -fsSL "$ELAN_INIT_URL" -o "$TMP_ELAN"
  python3 -B - "$TMP_ELAN" "$ELAN_INIT_SHA256" <<'PY'
import hashlib, sys
actual = hashlib.sha256(open(sys.argv[1], "rb").read()).hexdigest()
if actual != sys.argv[2]:
    raise SystemExit(f"ERROR: elan-init.sh sha256 mismatch: {actual} != {sys.argv[2]}")
PY
  sh "$TMP_ELAN" -y --default-toolchain none --no-modify-path
  rm -f "$TMP_ELAN"
  trap - EXIT
fi

if ! elan toolchain list | grep -Fq "$TOOLCHAIN"; then
  elan toolchain install "$TOOLCHAIN"
fi
export ELAN_TOOLCHAIN="$TOOLCHAIN"

VERSION="$(lean --version)"
echo "$VERSION"
if [[ "$VERSION" != *"version ${EXPECTED_LEAN},"* ]] || [[ "$VERSION" != *"$EXPECTED_COMMIT"* ]]; then
  echo "ERROR: Unexpected Lean toolchain: $VERSION" >&2
  exit 1
fi

if [[ ! -d "$MATHLIB_DIR/.git" ]]; then
  if [[ -d "$MATHLIB_DIR" && -n "$(ls -A "$MATHLIB_DIR")" ]]; then
    echo "Expected a new directory or a dedicated Mathlib checkout" >&2
    exit 1
  fi
  git init -q "$MATHLIB_DIR"
  git -C "$MATHLIB_DIR" remote add origin https://github.com/leanprover-community/mathlib4.git
fi
if [[ "$(git -C "$MATHLIB_DIR" rev-parse HEAD 2>/dev/null || true)" != "$MATHLIB_REV" ]]; then
  git -C "$MATHLIB_DIR" fetch --depth 1 origin "$MATHLIB_REV"
  git -C "$MATHLIB_DIR" checkout --detach "$MATHLIB_REV"
fi
git -C "$MATHLIB_DIR" diff --exit-code HEAD --

LIBS=()
while IFS= read -r line; do
  [[ -n "$line" ]] && LIBS+=("$line")
done < "$ROOT/meta/mathlib-modules.txt"

NEED_CACHE=0
for mod in "${LIBS[@]}"; do
  rel="$(printf '%s' "$mod" | tr . /).olean"
  if [[ ! -f "$MATHLIB_DIR/.lake/build/lib/lean/$rel" ]] && [[ ! -f "$MATHLIB_DIR/.lake/build/lib/$rel" ]]; then
    NEED_CACHE=1
    break
  fi
done

if [[ "$NEED_CACHE" == "1" ]]; then
  (
    cd "$MATHLIB_DIR"
    MATHLIB_NO_CACHE_ON_UPDATE=1 lake exe cache get "${LIBS[@]}"
  )
fi

for mod in "${LIBS[@]}"; do
  rel="$(printf '%s' "$mod" | tr . /).olean"
  if [[ ! -f "$MATHLIB_DIR/.lake/build/lib/lean/$rel" && ! -f "$MATHLIB_DIR/.lake/build/lib/$rel" ]]; then
    echo "Missing Mathlib object for $mod" >&2
    exit 1
  fi
done

for ns in EMC Erdos1020General; do
  if [[ -n "$(find "$MATHLIB_DIR/.lake" -maxdepth 6 \( -name "$ns" -o -name "${ns}.olean" \) -print -quit)" ]]; then
    echo "ERROR: Unexpected project namespace $ns found under $MATHLIB_DIR/.lake" >&2
    exit 1
  fi
done

git -C "$MATHLIB_DIR" diff --exit-code HEAD --
echo "Verified $TOOLCHAIN ($EXPECTED_COMMIT) and ${#LIBS[@]} pinned Mathlib modules at $MATHLIB_REV."
