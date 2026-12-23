from pathlib import Path
import sys,os,shutil,json
d,k,w=[Path(os.environ[key]) for key in ['D','K','W']]
sys.path.insert(0,str(d))
from prepare import *
from meter import run
from estimate import load
from ledger import encode
import verify
x=k/'input'
dest=k/'stress'
fixed=verify.read_instances(x/'instances.json',load(d/'pins.json')['instances'])
names=[tuple(n) for n,kind,sig,bod in map(json.loads,(dest/'raw.catalog').open()) if kind=='thm']
orig={tuple(n):m for m,n in map(json.loads,(x/'order').open())}
actual={i for i,n in enumerate(names) if n not in fixed}
chosen=[]
def flush():
 if tmp:chosen.append(tmp.copy());tmp.clear()
tmp=[]
last=None
for i in sorted(actual):
 n=names[i]
 m=orig[n]
 # All pieces preserve export order. Do not mix the two groups.
 group='p0' if 'P15dc4394f' in m else 'p1'
 typ=next((part for part in ('Payload','Forms','Columns','Gram','Routes') if m.endswith(part)),'')
 if (group,typ)!=last:flush();last=(group,typ)
 limit={'Payload':3,'Forms':32,'Columns':40,'Gram':40,'Routes':128}.get(typ,200)
 tmp.append(i)
 if len(tmp)>=limit:flush()
flush()
print(len(chosen),'parts',flush=True)
write(dest/'plan.json',chosen)
write(dest/'fixed.json',[i for i,n in enumerate(names) if n in fixed])
assert digest(dest/'raw.ndjson')==load(dest/'check.json')['sha']
print(run([verify.reader().with_name('project'),dest/'raw.ndjson',dest/'plan.json',dest/'exports',dest/'fixed.json'],dest/'project.log'),flush=True)
for j,g in enumerate(chosen):print(j,len(g),(dest/f'exports/part-{j:04d}.ndjson').stat().st_size,orig[names[g[0]]].split('.')[-1],names[g[0]][5:],flush=True)
