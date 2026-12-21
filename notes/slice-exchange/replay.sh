#!/bin/sh
set -eu
cd "$(dirname "$0")"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
if [ -z "${PYTHON:-}" ]; then
    PYTHON=python3
    if [ -x ../../.venv/bin/python ]; then PYTHON=../../.venv/bin/python; fi
fi
nice -n 15 "$PYTHON" - <<'PY'
if not __debug__:
    raise RuntimeError("Run without -O or PYTHONOPTIMIZE")
from cert3 import low
from fixed3 import fixed
from six3 import check as six
from boxes3 import boxes
from audit3 import run
from placements3 import main as placements
w=low()
assert six()==w
for d in range(3,12):
    checks=fixed(d,w)
    assert len(checks)==6
print('Degrees 3 through 11, 54 positive pivots')
boxes(w,12)
run()
placements()
print('PASS finite three-row certificate and independent cross-checks')
PY
