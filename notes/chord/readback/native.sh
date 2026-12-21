#!/usr/bin/env bash
# The project imports and all the C sources come from one checked snapshot.
set -euo pipefail
cd "$(dirname "$0")/../../.."
export LEAN_MEM_MB="${LEAN_MEM_MB:-4000}" LEAN_NUM_THREADS=1
base=notes/chord/readback
target=Erdos1020General.SymbolWeights
case "${1:-}" in
    --signs|--inspect-point) target=Erdos1020General.DyadStatement ;;
esac
fresh=
case "${CHORD_FRESH:-0}" in
    0) ;;
    1) fresh=--fresh ;;
    *) echo "CHORD_FRESH must be 0 or 1" >&2; exit 2 ;;
esac
mkdir -p build
work="$PWD"/$(mktemp -d "build/chord-replayed.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
# Hold stdout until the wrapper has also done its post-run source checks.
nice -n 15 ./scripts/lean.sh incremental $fresh "$target" --run \
    bash -c 'out=$1; shift; exec "$@" >"$out"' chord-run "$work/result" \
    "$base/compiled.sh" "$@" >&2
cat "$work/result"
