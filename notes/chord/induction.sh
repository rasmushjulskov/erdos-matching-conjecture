#!/usr/bin/env bash
# The default incremental check covers every root in the public source manifest.
set -euo pipefail
cd "$(dirname "$0")/../.."
if [[ ${1:-} == --list && $# == 1 ]]; then
    exec python3 -B -S -c 'import json; print(*json.load(open("meta/lean-closure.json"))["roots"], sep="\n")'
fi
exec ./scripts/lean.sh incremental "$@"
