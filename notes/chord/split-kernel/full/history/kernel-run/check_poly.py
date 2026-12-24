import os,sys,shutil
from pathlib import Path
w,k,d=[Path(os.environ[key]) for key in ['W','K','D']]
sys.path.insert(0,str(d/'full'))
from proof import *
from prepare import check_inputs
from budget import Oversize
turn=Turn(k,535)
temp=k/'polys'
temp.mkdir(exist_ok=True)
std=official(w/'standard.ndjson',temp)
fix=verify.read_instances(k/'input/instances.json',PINS['instances'])
p=k/'stress'
h=load(p/'check.json')
assert h['sha']=='b14047dd7d4c94a3c514e97fa6f7d0aef78d1c38c850cdf719fc0a5c2d85b919'
ref,_=verify.read_catalog(p/'raw.ndjson',temp,'page',h['sha'],piece=True)
assert digest(k/'input/index.json')==INDEX
used=check_inputs(k/'input',p/'export.log',load(k/'input/index.json'))
assert used==h['used']
t=[n for n,item in ref.items() if item[0]=='thm']
groups=load(p/'plan.json')
assert sorted(j for g in groups for j in g)==[j for j,n in enumerate(t) if n not in fix]
b=tools()
print(b,flush=True)
memo=dict(page='poly',raw=h['sha'],target=TARGET,groups=groups,used=used,order=digest(k/'input/order'),reference=verify.union_digest(ref))
bind=key(memo)
if not (p/'group.json.gz').exists():store(p/'group.json.gz',memo)
assert key(load(p/'group.json.gz'))==bind
out=k/'proof'/'poly'
out.mkdir(parents=True,exist_ok=True)
done=load(out/'current.json') if (out/'current.json').exists() else {}
order=list(dict.fromkeys([7,48,5,46,25,58,32,61,41,65,21,56,*range(len(groups))]))
for i in order:
 name=f'{i:04d}'
 if name in done:
  assert digest(out/(name+'.json.gz'))==done[name]
  continue
 if not turn.ready(40):break
 file=p/'exports'/f'part-{i:04d}.ndjson'
 print('Checking',i, len(groups[i]),file.stat().st_size,flush=True)
 try:
  result=prove(file,temp,'poly',name,{t[j] for j in groups[i]},ref,std,fix,bind,b,turn)
 except Oversize as x:
  print('OVER LIMIT',i,x,flush=True)
  raise
 sig=store(out/(name+'.json.gz'),result)
 done[name]=sig
 store(out/'current.json',done)
 assert digest(out/(name+'.json.gz'))==sig
 print('sealed',i,result['nanoda'],len(done),'of',len(groups),flush=True)
 file.unlink()
print('yield',len(done),turn.highwater,turn.lowwater,flush=True)
