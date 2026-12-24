from pathlib import Path
import sys,os,shutil,json
d,k,w=[Path(os.environ[key]) for key in ['D','K','W']]
sys.path.insert(0,str(d))
from prepare import *
from meter import run
from estimate import load
x=k/'input'
lean,env=lean_env(x)
with (x/'order').open('wb') as stream:
 stats=run([*lean,'--run',d/'full/Sequence.lean','names','modules','extra','providers','delegated'],x/'order.log',cwd=x,out=stream,env=env)
print(stats,flush=True)
used=check_inputs(x,x/'order.log',load(x/'index.json'))
wanted={tuple(json.loads(q)) for q in (x/'names').read_text().splitlines()}
pairs=[(m,tuple(n)) for m,n in map(json.loads,(x/'order').open())]
assert len(pairs)==len(wanted) and wanted=={n for m,n in pairs}
print(len(pairs),'total',len(used),'modules',digest(x/'order'),flush=True)
