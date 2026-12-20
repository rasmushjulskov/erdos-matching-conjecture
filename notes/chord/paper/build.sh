#!/bin/bash
# Keep all generated auxiliaries outside the source directory.
set -euo pipefail
cd "$(dirname "$0")/../../.."
paper="$PWD/notes/chord/paper"
out="$PWD/build/manuscript"
mkdir -p "$out"
nice -n 15 "${PYTHON:-python3}" "$paper/audit_paper.py"
if [[ -n "${TECTONIC:-}" ]]; then
    engine="$TECTONIC"
elif command -v tectonic >/dev/null; then
    engine="$(command -v tectonic)"
elif [[ -x "$PWD/build/typeset/bin/tectonic" ]]; then
    engine="$PWD/build/typeset/bin/tectonic"
    export XDG_CACHE_HOME="$PWD/build/typeset/cache"
else
    engine=""
fi
if [[ -n "$engine" ]]; then
    opts=(--keep-logs -k --outdir "$out")
    if [[ "${CACHED_ONLY:-0}" == 1 ]]; then opts+=(-C); fi
    nice -n 15 "$engine" "${opts[@]}" "$paper/main.tex"
else
    (
        cd "$paper"
        for pass in 1 2 3; do
            nice -n 15 pdflatex -interaction=nonstopmode -halt-on-error -no-shell-escape \
                -output-directory "$out" main.tex > "$out/latex-$pass.log"
        done
    )
fi
if grep -E 'Overfull|Missing character|There were undefined|multiply defined|Reference .* undefined|Citation .* undefined' "$out/main.log"; then
    echo 'Review the typesetting log before using this PDF.' >&2
    exit 1
fi
echo "Built $out/main.pdf"
