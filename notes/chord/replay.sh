#!/bin/bash
# A fresh directory keeps the records of different runs separate.
set -euo pipefail
cd "$(dirname "$0")/../.."
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
export MKL_NUM_THREADS=1 LEAN_NUM_THREADS=1 LEAN_MEM_MB="${LEAN_MEM_MB:-12000}"
if [[ -z "${PYTHON:-}" ]]; then
    PYTHON="$(command -v python3)"
    if [[ -x .venv/bin/python ]]; then PYTHON="$PWD/.venv/bin/python"; fi
fi
export PYTHON
mkdir -p build
out="${OUT:-$(mktemp -d "$PWD/build/chord.XXXXXXXX")}"
mkdir -p "$out"
out="$(cd "$out" && pwd)"
run() { nice -n 15 "$PYTHON" -u "$@"; }
echo "Replay directory $out"
run - <<'PY'
import sys
from importlib.metadata import version
if not __debug__:
    raise RuntimeError('Assertions required')
print(sys.version)
for name in ['python-flint','numpy','scipy','clarabel']:
    print(name,version(name))
PY
basic() {
    ./notes/slice-exchange/replay.sh
    run notes/chord/graph.py
    run notes/chord/audit_scalar.py
    run notes/selector/audit_gap.py
    run notes/selector/audit_entropy.py
    run tools/emc search --k 3 --r 3 --mode exhaust
    run notes/boundary/audit.py
    run notes/chord/cap_test.py
    run notes/chord/audit_selector.py
    run notes/chord/audit_exact.py
    run notes/chord/direct/run.py
    run notes/chord/audit_marked.py
    run notes/chord/audit_transport.py
}
four() { run notes/chord/four_row.py all; }
bulk() { ./notes/chord/bulk.sh; }
star() { ./notes/chord/star.sh; }
part() {
    local group="$1"
    if [[ "${SAVE:-0}" == 1 ]]; then
        export CHORD_EXPORT="$out/$group"
        mkdir "$CHORD_EXPORT"
    else
        unset CHORD_EXPORT
    fi
    "$group" | tee "$out/$group.log"
    run notes/chord/check_cover.py "$group" "$out/$group.log"
    if [[ "${SAVE:-0}" == 1 && "${CHECK:-1}" == 1 ]]; then
        run notes/chord/inventory.py "$group" "$out/$group" | tee "$out/$group-checked.log"
    fi
    unset CHORD_EXPORT
}
unset CHORD_EXPORT
case "${1:-all}" in
    basic) basic | tee "$out/basic.log" ;;
    lean) ./notes/chord/induction.sh | tee "$out/lean.log" ;;
    four|bulk|star) part "$1" ;;
    all)
        basic | tee "$out/basic.log"
        part four
        part bulk
        part star
        echo 'PASS three-row base, scalar checks, and all four-row and general signs'
        ;;
    *) echo "Use basic, four, bulk, star, lean or all" >&2; exit 2 ;;
esac
