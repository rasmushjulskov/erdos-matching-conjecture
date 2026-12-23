set -eu
U="$K/test-worker"
kit="$K/portable.zip"
runpy() { python3 -B -S -u "$X/$1.py" "${@:2}"; }
sha() { shasum -a 256 "$1"|awk '{print $1}'; }
platform() { python3 -B -S -c 'import sys;from pathlib import Path;sys.path.insert(0,sys.argv[1]);from peer import local_stamp,key; print(key(local_stamp(Path(sys.argv[2])/"input")))' "$X" "$1"; }
runpy test_full
runpy check_receipts "$K" || echo "receipt diagnostic failed"
runpy placements "$K" "$W/reach5/names.sqlite" || echo "placement diagnostic failed"
if test ! -f "$kit"; then runpy kit make "$K" "$W" "$kit"; fi
if test ! -f "$U/input/binary.json"; then
  runpy kit receive "$U" "$kit" --pin "$(sha "$kit")" --only leaf-1069 leaf-0274 --assembly "$B"
fi
pkg="$K/test-bundle.zip"
if test ! -f "$pkg"; then runpy share send "$K" "$pkg" --only poly core-003; fi
if runpy share receive "$U" "$pkg" --only poly core-003 --pin "$(sha "$pkg")" --platform "$(printf '%064d' 0)" > "$K/logs/bad-platform" 2>&1; then echo "accepted wrong worker"; exit 1; fi
grep -q 'unapproved transfer platform' "$K/logs/bad-platform"; echo "wrong platform rejected"
if runpy share receive "$U" "$pkg" --only poly core-003 --pin "$(printf '%064d' 0)" --platform "$(platform "$K")" > "$K/logs/bad-archive" 2>&1; then echo "accepted wrong archive"; exit 1; fi
grep -q 'receipt archive digest' "$K/logs/bad-archive"; echo "wrong receipt archive rejected"
for round in 1 2; do runpy share receive "$U" "$pkg" --only poly core-003 --pin "$(sha "$pkg")" --platform "$(platform "$K")"; done
runpy compose "$U" --partial
runpy run "$U" --only leaf-1069 --seconds 360
if test -f "$U/proof/leaf-1069/sealed.json"; then
  pkg="$U/test-leaf.zip"
  if test ! -f "$pkg"; then runpy share send "$U" "$pkg" --only leaf-1069; fi
  runpy share receive "$K" "$pkg" --only leaf-1069 --pin "$(sha "$pkg")" --platform "$(platform "$U")"
  runpy compose "$K" --partial
fi
