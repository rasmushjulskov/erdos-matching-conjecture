#!/bin/sh
set -eu
cd "$(dirname "$0")"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
if [ -z "${PYTHON:-}" ]; then
    PYTHON=python3
    if [ -x ../../.venv/bin/python ]; then PYTHON=../../.venv/bin/python; fi
fi
run() { nice -n 15 "$PYTHON" -u "$@"; }
run -c 'assert __debug__; import sys; sys.exit(0 if __debug__ else 1)'
run star_grid.py all 5 24 3 23
run star_lines.py all y 5 24 24 7
run star_lines.py all x 3 23 24 7
echo 'PASS marked system on k <= 24 or r <= 23'
