#!/usr/bin/env bash
# Called through local.sh in one shared worker, from the project root.
set -euo pipefail
mode="${1:?expected toy or sample}"
out="${2:?use a fresh directory below build}"
d=notes/chord/split-kernel
case "$mode" in
  toy) ;;
  sample) assembly="${3:?expected the read-only assembly directory}" ;;
  *) echo 'expected toy or sample' >&2; exit 2 ;;
esac
test ! -e "$out" || { echo "Use a fresh output directory" >&2; exit 2; }
mkdir -p "$out"
p="$out/pinned"
r="$out/resolved"
cargo build --offline --locked --release -j1 --manifest-path "$d/Cargo.toml"
run_split_python() { python3 -B -S "$d/$1.py" "${@:2}"; }
read_split_pin() {
  python3 -B -S -c 'import json,sys; print(json.load(open(sys.argv[1]))[sys.argv[2]])' "$d/pins.json" "$1"
}
if [ "$mode" = toy ]; then
  run_split_python prepare "$p"
  run_split_python controls "$p" "$out/controls"
  exit 0
fi
run_split_python prepare "$p" "$assembly"
run_split_python controls "$p" "$out/controls"
run_split_python resolve "$p" "$assembly" "$r"
run_split_python census "$r" "$assembly"
run_split_python instances "$r"
run_split_python bounded compile "$r"
catalog="$CARGO_TARGET_DIR/release/catalog"
"$catalog" "$p/pilots.ndjson" > "$out/first.catalog"
run_split_python bounded extremes "$r" "$assembly" "$out/first.catalog" "$(read_split_pin instances)"
"$catalog" "$r/extremes.ndjson" > "$out/second.catalog"
cat "$out/first.catalog" "$out/second.catalog" > "$out/earlier.catalog"
run_split_python bridges export "$r" "$assembly" "$out/earlier.catalog" "$(read_split_pin instances)"
run_split_python bounded top "$r"
run_split_python upper "$r" "$p" "$assembly" "$out/upper" "$(read_split_pin top)"
run_split_python campaign "$p" "$r" "$out/check" "$d/pins.json"
run_split_python crosscheck "$p" "$r" "$out/check/audit" "$out/stock"
run_split_python leaf8 export "$p" "$r" "$assembly" "$out/eight"
run_split_python leaf8 audit "$p" "$r" "$out/eight" "$out/eight-result" \
  "$(read_split_pin batch)" "$(read_split_pin batch_instances)"
run_split_python reach "$r" "$out/walk" "$out/check" "$out/stock"
run_split_python scope "$p" "$r" "$assembly" "$out/walk" "$out/single"
run_split_python evidence "$p" "$r" "$out/check" "$out/stock" "$out/upper" \
  "$out/controls" "$r/census.json" "$out/results.json" "$out/eight-result" "$out/walk"
