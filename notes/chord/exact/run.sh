#!/bin/bash
# Python with third-party packages disabled. Only local source is imported.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
run() { nice -n 15 "${PYTHON:-python3}" -S -u "$@"; }
basic() {
    run "$here/../paper/audit_paper.py"
    run "$here/../audit_scalar.py"
    run "$here/audit.py"
    run "$here/record.py"
    run "$here/domains.py"
    run "$here/added_slot.py"
    run "$here/three_low.py"
    run "$here/three_high.py"
    echo 'PASS three-row bound, scalar comparisons and integer arithmetic tests'
}
case "${1:-basic}" in
    basic) basic ;;
    all)
        basic
        run "$here/verify.py" all "${2:?Supply the root of the raw witness files}"
        echo 'PASS all regions of the finite matching calculation'
        ;;
    four|bulk|star) run "$here/verify.py" "$@" ;;
    *) echo 'Use basic, four, bulk, star or all' >&2; exit 2 ;;
esac
