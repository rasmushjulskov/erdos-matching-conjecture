from pathlib import Path
import json
w=Path('build/split-kernel')
def read(a):return json.loads(a.read_text())
fixed={tuple(k) for k in read(w/'strict/instances.json')}
first,second=[w/'final1'/name/'input.catalog' for name in ['first','second']]
def earlier(file):return [k for k,t,_,_ in map(json.loads,file.read_text().splitlines()) if t=='thm' and tuple(k) not in fixed]
for label, vals in [('extremes',earlier(first)),('bridges',earlier(first)+earlier(second))]:
    raw=''.join(sorted(json.dumps(n,ensure_ascii=False)+'\n' for n in vals))
    assert raw==(w/'strict'/(label+'.cuts')).read_text(),(label,len(vals))
    print("identical cut manifest:",label,len(vals))
r=read(w/'resolved/index.json')
m=[name for name in r if name.startswith('Erdos1020General.SignWitness') and name.endswith('Conclusion')]
print('sign ends', len(m))
print('possible specific name conflicts', [name for name in m if not name.startswith(('Erdos1020General.SignWitnessWord','Erdos1020General.SignWitnessRect','Erdos1020General.SignWitnessStrip','Erdos1020General.SignWitnessDyad'))][:3])
