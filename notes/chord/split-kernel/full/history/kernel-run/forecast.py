"""Estimate wall time from actual occupied turns. This never approves any receipt."""
from pathlib import Path
from collections import Counter,defaultdict
import time,os,json,gzip,sys
k=Path(__file__).parent.resolve()
x=Path('notes/chord/split-kernel/full')
sys.path.insert(0,str(x.resolve()))
from routes import validate, NAMES
from proof import load
from balance import types
from groups import assignments
plan=load(k/'input/plan.json.gz')
by={s['tag']:s for s in plan['pages']}
v=validate(plan,load(k/'assignment.json')['allocation'])
now=time.time()
slots=int(sys.argv[1]) if len(sys.argv)>1 else 0
start_seconds=0
def clock(s):return time.strftime('%H:%M',time.gmtime(s))
def classification(t):
 p=by[t]
 if p['kind']!='leaf':return p['kind']
 ks=types(p)
 if len(ks)>1:return 'mixed'
 name=next(iter(ks))
 return name+('+' if name=='Word' and assignments()[t][0]>3000 else '')
cost={tag:float(sec) for w,i,tag,n,prior,sec in (r.split() for r in (x/'balanced.tsv').read_text().splitlines()[1:])}
# Correct price for point pages moved from the nominal worker.
for m in ('one','two'):
 for tag in v[m]:
  if tag in {'leaf-%04d'%d for d in range(2066,2155,8)}:cost[tag]=155
stats=defaultdict(Counter)
jobs={}
setup=0
returns=0
for w in NAMES:
 worker=k if w=='original' else k/'workers'/w
 durations=defaultdict(float)
 who='linux' if w=='linux' else 'mac'
 for f in ((k/'transfers/ready').glob('*.json') if who=='linux' else (worker/'timing').glob('*.json')):
  d=load(f)
  durations[d['tag']]+=(d['stop']-d['start'])/1e9
 things=[]
 complete=0
 for t in v[w]:
  p=by[t]
  if p['kind']=='final':continue
  kind=classification(t)
  seal=worker/'proof'/t/'sealed.json'
  arrived=k/'proof'/t/'sealed.json'
  if seal.is_file() or arrived.is_file():
   complete+=1
   if not cost[t] or not durations[t] or t=='core-006':continue
   stats[who,kind].update(n=1,actual=durations[t],prior=cost[t])
   if not arrived.exists():returns+=1
  else:
   n=assignments()[t][0]
   proof=worker/'proof'/t
   current=proof/'current.json'
   done=0
   if current.is_file():
    for name in load(current):
     done+=load(proof/(name+'.json.gz'))['owners']
   allocated=cost[t]*(1-done/n)
   things.append((who,kind,t,allocated))
   if who=='linux' and not (k/'transfers'/(t+'.json')).exists():setup+=14 if kind.startswith('Word') else 16
   if w!='original':returns+=1
 jobs[w]=things
print('observed actual/prior by form', ' '.join('%s.%s=%.2f(%d)'%(a,b,s['actual']/s['prior'],s['n']) for (a,b),s in sorted(stats.items())))
out=Counter()
for w,L in jobs.items():
 for who,kind,t,budget in L:
  s=stats[who,kind]
  # Retain three pages' worth of the model for unobserved variation.
  ratio=(s['actual']+budget*3)/(s['prior']+budget*3) if budget else 1
  out[w]+=budget*ratio
overage=(setup+slots*60+returns*1.5)/3
print('as of',clock(now),'UTC. Mac allowance for setup, collection and slot contention per worker',round(overage),'seconds')
for w in NAMES:
 seconds=(overage if w!='linux' else 0)+out[w]
 print('%s %d pending %d s estimate %s UTC'%(w,len(jobs[w]),seconds,clock(now+seconds)))
