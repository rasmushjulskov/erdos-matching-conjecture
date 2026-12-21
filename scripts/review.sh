#!/usr/bin/env bash
# Start in a clean clone. Store transcripts and archives outside the clone.
set -euo pipefail
cd "$(dirname "$0")/.."
check=0
if [[ ${1:-} == --preflight ]]; then
    check=1
    shift
fi
if [[ $# != 2 || $1 != /* || $2 != /* ]]; then
    echo "Usage: scripts/review.sh [--preflight] /absolute/compact.zip /absolute/mathlib4" >&2
    exit 2
fi
archive=$1
mathlib=$2
export PATH="$HOME/.elan/bin:$PATH"
export PYTHONDONTWRITEBYTECODE=1 LEAN_NUM_THREADS=1 LEAN_JOBS=1
export LEAN_MEM_MB="${LEAN_MEM_MB:-12000}" CHORD_FRESH=1
unset PYTHONOPTIMIZE PYTHONPATH PYTHONHOME
ulimit -S -s 65520 2>/dev/null || true
revision=$(git rev-parse --verify HEAD)
state=$(git status --porcelain)
if [[ -n $state ]]; then
    echo "Use a clean checkout for the review run" >&2
    exit 1
fi
printf 'Reviewing %s\n' "$revision"
python3 -B -S scripts/leak_scan.py
python3 -B -S scripts/lean_scan.py
python3 -B -S scripts/check_release.py "$archive"
python3 -B -S tests/test_check_release.py
python3 -B -S tests/test_theorems.py
python3 -B -S tests/test_reader_guards.py
python3 -B -S ci/with-lean.py "$mathlib"
if [[ $check == 1 ]]; then
    echo "Preflight only. No project build or numerical verification was performed."
    exit 0
fi
out=$(mktemp -d "${TMPDIR:-/tmp}/matching-review.XXXXXXXX")
printf 'Keeping the transcript and build log in %s\n' "$out"
printf '%s\n' "$revision" >"$out/revision.txt"
if ! python3 -B -S ci/with-lean.py "$mathlib" ./notes/chord/compact.sh \
        "$archive" --direct >"$out/direct.txt" 2>"$out/build.log"; then
    tail -n 25 "$out/build.log" >&2
    echo "Replay failed. See $out/build.log" >&2
    exit 1
fi
test "$revision" = "$(git rev-parse HEAD)"
test -z "$(git status --porcelain)"
python3 -B -S scripts/check_release.py "$archive" --log "$out/direct.txt"
grep -Fx 'PASS verify w = true' "$out/direct.txt"
printf 'Compiled execution completed. The Lean implication is conditional on this computation.\n'
