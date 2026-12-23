set -eu
python3 -B -S - <<'PY'
import os,sys
from pathlib import Path
sys.path.insert(0,os.environ['X'])
from proof import load,digest,PINS
from plan import RAW_POLY
from budget import Turn
base=Path(os.environ['K'])
turn=Turn(base)
assert (base/'proof/poly/sealed.json').exists()
views={base/'trial/native.ndjson':PINS['extremes'],base/'stress/raw.ndjson':RAW_POLY}
for f in (base/'stress/exports').glob('part-*.ndjson'):
    slot=f.stem.split('-')[1]
    views[f]=load(base/'proof/poly'/(slot+'.json.gz'))['sha256']
total=0
for f,h in views.items():
    if f.exists():
        assert not f.is_symlink() and digest(f)==h,(f,h)
        total+=f.stat().st_size
for f in views:
    if f.exists():f.unlink()
print('removed duplicate pilot bytes',total,flush=True)
PY
python3 -B -S "$X/compose.py" "$K" --partial
python3 -B -S - <<'PY'
import os,json
from pathlib import Path
w=Path(os.environ['K'])/'input/lib'
with (Path(os.environ['K'])/'test-pairs').open('w') as stream:
    for m in ['EMC/Basic','Erdos1020General/StampClosing','Erdos1020General/StampTheorem','Erdos1020General/PocketAt33']:
        files=[str(w/(m+e)) for e in ['.olean','.olean.server','.olean.private'] if (w/(m+e)).is_file()]
        assert files,m
        print(json.dumps([files,files]),file=stream)
PY
"$LEAN_BIN" -j1 -M12000 -s131072 --run "$X/Compare.lean" "$K/test-pairs" > "$K/compare-test.log" 2>&1 || { head -c1200 "$K/compare-test.log"; exit 1; }
head -c 580 "$K/compare-test.log"
