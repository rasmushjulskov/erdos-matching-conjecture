from pathlib import Path
from datetime import datetime, timezone
from collections import defaultdict
import json,time,sys
k=Path(__file__).parent
def epoch(t):
 return int(datetime.fromisoformat('2026-12-23T'+t+'+00:00').timestamp()*1e9) if ':' in t else int(t)
start=epoch(sys.argv[1])
end=epoch(sys.argv[2]) if len(sys.argv)>2 else time.time_ns()
assert start<end<=time.time_ns()
for role in ('original','one','two','linux'):
 if role=='linux':fs=(k/'transfers/ready').glob('*.json')
 else:fs=((k if role=='original' else k/'workers'/role)/'timing').glob('*.json')
 rows=defaultdict(list)
 for f in fs:
  data=json.loads(f.read_text());rows[data['tag']].append(data)
 count=whole=0; periods=[]
 for t,r in rows.items():
  ss=min(x['start'] for x in r);tt=max(x['stop'] for x in r)
  if start<=tt<end and any(x.get('complete',True) for x in r):
   count+=1
   if ss>=start:whole+=1
   periods.append((ss,t,round(sum(x['stop']-x['start'] for x in r)/1e9)))
 print(role,count,'sealed',whole,'whole',round(whole*3600e9/(end-start),1),'/h',str([(t,d) for _,t,d in sorted(periods)])[:145])
