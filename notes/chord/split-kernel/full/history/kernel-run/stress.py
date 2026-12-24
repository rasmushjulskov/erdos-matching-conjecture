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
lean,env=lean_env(x)
env['LEAN_PATH']=str(k/'trial')+':'+env['LEAN_PATH']
fixed=verify.read_instances(x/'instances.json',load(d/'pins.json')['instances'])
names=[tuple(json.loads(q)) for q in (x/'names').read_text().splitlines()]
assert len(names)==157058
mods=['Erdos1020General.SignWitnessDyad'+p+'Conclusion' for p in ['P15dc4394f','Pec1cb68a5']]
dest=k/'stress'
dest.mkdir(exist_ok=True)
target=[NS+n+'.sign' for n in ['P15dc4394f','Pec1cb68a5']]
notcut={n for n in names if any(m in verify.dotted(n) for m in ['P15dc4394f','Pec1cb68a5'])}
print('expected',len(notcut),flush=True)
(dest/'earlier').write_text(''.join(encode(n)+'\n' for n in names if n not in fixed and n not in notcut))
(dest/'extra').write_text('')
path=dest/'raw.ndjson'
assert shutil.disk_usage(dest).free>45_550_000_000
with path.open('wb') as stream:
 stats=run([k/'trial/dump',dest/'earlier',dest/'extra',*mods,'--',*QUOT,*target],dest/'export.log',cwd=x,out=stream,env=env)
print('polynomial export',stats,path.stat().st_size,flush=True)
used=check_inputs(x,dest/'export.log',load(x/'index.json'))
sha=digest(path)
items,read=verify.read_catalog(path,dest,'raw',sha,piece=True)
thm=[n for n,v in items.items() if v[0]=='thm']
print('found',len(thm),'other',len(set(thm)-notcut-fixed),'missing',len(notcut-set(thm)),'modules',len(used),'sha',sha,flush=True)
write(dest/'check.json',dict(used=used,sha=sha,stats=stats,read=read))
