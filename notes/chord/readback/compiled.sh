#!/usr/bin/env bash
# Compile only the integer operations, with the same pinned toolchain as the proofs.
# The shared library is used only to run an external arithmetic comparison.
set -euo pipefail
cd "$(dirname "$0")/../../.."
export LEAN_MEM_MB="${LEAN_MEM_MB:-4000}" LEAN_NUM_THREADS=1
ulimit -S -s 65520 2>/dev/null || true
mkdir -p build
temp="$PWD"/$(mktemp -d "build/chord-symbolic.XXXXXXXX")
trap 'rm -rf "$temp"' EXIT
base=notes/chord/readback
leanbin=${LEAN_BIN:?use native.sh}
leanc=$(dirname "$leanbin")/leanc
snapshot=$(cd "${LEAN_BUILD_DIR:?use native.sh}"/../../.. && pwd)
test "$snapshot" != "$PWD"
test -d "$snapshot/src"
obj=()
mkdir -p "$temp/Erdos1020General"
modules=(SymbolOrder SymbolSparse SymbolData SymbolTurn SymbolRoute SymbolBundle)
runner=ReadForms
init=SymbolBundle
if [[ ${1:-} == --signs || ${1:-} == --inspect-point ]]; then
    mode=$1
    shift
    modules+=(DyadCore DyadOps DyadChain DyadGram DyadSign DyadMake DyadSeries DyadSpot DyadBinary)
    runner=CheckSigns
    if [[ $mode == --inspect-point ]]; then runner=InspectPoint; fi
    init=DyadBinary
fi
for name in "${modules[@]}"; do
    f="$temp/$name"
    LEAN_PATH="$temp" nice -n 15 "$leanbin" -j1 -M"$LEAN_MEM_MB" -s131072 -R "$snapshot/src" \
        -o "$temp/Erdos1020General/$name.olean" -c "$f.c" \
        "$snapshot/src/Erdos1020General/$name.lean" >&2
    nice -n 15 "$leanc" -c -O3 -DLEAN_EXPORTING -fPIC -o "$f.o" "$f.c"
    obj+=("$f.o")
done
case "$(uname -s)" in
    Darwin) lib="$temp/arithmetic.dylib" ;;
    *) lib="$temp/arithmetic.so" ;;
esac
nice -n 15 "$leanc" -shared -o "$lib" "${obj[@]}"
if [[ $runner == CheckSigns && " $* " != *" --list "* ]]; then
    nice -n 15 "${PYTHON:-python3}" -S "$base/attest.py" kernel
fi
nice -n 15 "$leanbin" -j1 -M"$LEAN_MEM_MB" -s131072 \
    --plugin="$lib=initialize_Erdos1020General_$init" --run "$base/$runner.lean" "$@"
