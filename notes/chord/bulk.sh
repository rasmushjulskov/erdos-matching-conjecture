#!/bin/sh
set -eu
cd "$(dirname "$0")"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
if [ -z "${PYTHON:-}" ]; then
    PYTHON=python3
    if [ -x ../../.venv/bin/python ]; then PYTHON=../../.venv/bin/python; fi
fi
run() { nice -n 15 "$PYTHON" -u "$@"; }
run - <<'PY'
if not __debug__:
    raise RuntimeError("Run with assertions enabled")
from importlib.metadata import version
for name in ['numpy','scipy','clarabel','python-flint']:
    print(name, version(name))
PY
run ../boundary/small.py
run ../boundary/tail.py
run cap_test.py
run audit.py
run corner.py
run grid.py bulk 5 24 3 23
run bands.py bulk x 3 23 24 7
run bands.py bulk y 5 24 24 7
run rectangles.py bulk
echo 'PASS four regions over every k >= 5 and r >= 3'
