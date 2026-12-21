#!/usr/bin/env bash
# Optional independent type comparison with the pinned public formulation.
set -euo pipefail
cd "$(dirname "$0")/../.."
ulimit -S -s 65520 2>/dev/null || true
export LEAN_MEM_MB="${LEAN_MEM_MB:-4000}" LEAN_NUM_THREADS=1
exec nice -n 15 ./scripts/lean.sh incremental Erdos1020General.DyadStatement --run \
    python3 -S -u notes/chord/upstream/compare.py "$@"
