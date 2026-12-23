set -eu
python3 -B -S -u "$X/compose.py" "$K" --partial --only library-000 library-001 library-002 library-003 library-004
python3 -B -S - "$K" <<'PY'
import sys,pathlib,json,shutil
k=pathlib.Path(sys.argv[1])
r=json.loads((k/'partial.json').read_bytes())
assert r['status']=='PARTIAL ONLY' and r['owners']==18323 and r['missing']==0 and r['pieces']==13 and set(r['axioms'])=={'propext','Quot.sound','Classical.choice'},r
shutil.copyfile(k/'partial.json',k/'library.json')
print("Library only: all 18323 owned, no missing names",flush=True)
PY
python3 -B -S -u "$X/compose.py" "$K" --partial
