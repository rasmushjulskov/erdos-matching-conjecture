#!/usr/bin/env bash
# Unpack an arbitrary proposal and run the checked program in an isolated build.
set -euo pipefail
cd "$(dirname "$0")/../.."
export LEAN_MEM_MB="${LEAN_MEM_MB:-4000}" LEAN_NUM_THREADS=1
base=notes/chord/readback
if [[ ${1:-} == --compact && $# -ge 2 ]]; then
    files=("$2")
    decoder=(notes/chord/exact/compact.py expand)
    shift 2
elif [[ ${1:-} != --compact && $# -ge 2 ]]; then
    files=("$1" "$2")
    decoder=("$base/payload.py")
    shift 2
else
    echo "Expected the main and three-row archives or --compact ARCHIVE" >&2
    exit 2
fi
work=$(mktemp -d "${TMPDIR:-/tmp}/chord-signed.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
sample=
list=
for arg in "$@"; do
    if [[ $arg == --sample ]]; then sample=--sample; fi
    if [[ $arg == --list ]]; then list=1; fi
done
py=(nice -n 15 "${PYTHON:-python3}" -S)
"${py[@]}" "$base/attest.py" inputs "${files[@]}" >"$work/before"
"${py[@]}" "${decoder[@]}" "${files[@]}" "$work/data" $sample >&2
"$base/native.sh" --signs "$work/data" "$@" >"$work/result"
"${py[@]}" "$base/attest.py" inputs "${files[@]}" >"$work/after"
cmp "$work/before" "$work/after" >&2
if [[ $list ]]; then
    cat "$work/result"
else
    cat "$work/before" "$work/result" >"$work/report"
    "${py[@]}" "$base/attest.py" finish "$work/report"
fi
