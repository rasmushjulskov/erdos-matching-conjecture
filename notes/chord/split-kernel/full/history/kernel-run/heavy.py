from pathlib import Path
import sys,json,gzip
from collections import Counter
k=Path(__file__).parent
def read(p):return json.load((gzip.open if p.suffix=='.gz' else open)(p))
order={tuple(name):mod.split('.')[-1][5:] for mod,name in map(json.loads,(k/'input/order').open())}
p=read(k/'input/plan.json.gz')
for spec in p['pages']:
 if spec['kind']!='application':continue
 t=spec['tag']
 for b in [k,k/'workers/one',k/'workers/two']:
  path=b/'proof'/t
  if (path/'reference.json.gz').is_file():break
 print(t,b.name)
 if not (path/'reference.json.gz').is_file():
  ids=set(spec['ids']);print('not begun',Counter(order[tuple(json.loads(x)[1])] for i,x in enumerate((k/'input/order').open()) if i in ids).most_common(10));continue
 items=[order.get(tuple(n))for n,kind,*_ in read(path/'reference.json.gz') if kind=='thm']
 groups=read(path/'group.json.gz')['groups']
 for j,g in enumerate(groups):
  f=path/('%04d.json.gz'%j)
  if f.exists():
   d=read(f); cost=d['nanoda'];peak=max(cost['footprint_mb'],cost['rss_mb'])
   if peak<5500:continue
   info='%.0fMB'%peak
  else:info='pending'
  print(j,info,' '.join(m+':'+str(n) for m,n in Counter(items[i] for i in g).most_common(5)))
