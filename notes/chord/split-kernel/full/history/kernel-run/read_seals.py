"""Partial graph test on an immutable snapshot of the sealed set. No admission."""
import os,sys,time,tempfile
from pathlib import Path
src=Path('notes/chord/split-kernel/full')
sys.path.insert(0,str(src.resolve()))
from compose import reconstruct
from proof import key,load,digest,require,store
from budget import Turn
from plan import PLAN
base=Path('build/kernel-run').resolve()
turn=Turn(base)
turn.guard(full=True,reserve=950_000_000)
pages=load(base/'input/plan.json.gz')['pages']
held={p['tag']:key(load(base/'proof'/p['tag']/'sealed.json')) for p in pages if (base/'proof'/p['tag']/'sealed.json').is_file()}
print('sample',len(held),key(held),time.strftime('%FT%TZ',time.gmtime()),flush=True)
with tempfile.TemporaryDirectory(dir=base,prefix='snapshot-') as name:
    view=Path(name)
    for sub in ('input','proof','assign','transfers','peers','assignment.json'):
        (view/sub).symlink_to(base/sub)
    result=reconstruct(view,turn,view,partial=True,selected=sorted(held))
    require(result['admitted']==key(held) and result['plan']==PLAN and result['status']=='PARTIAL ONLY','seal set changed')
    store(base/'samples'/(key(held)+'.json'),dict(tags=held,summary=result))
    print('sample',len(held),'owners',result['owners'],'edges',result['edges'],'unresolved',result['missing'],'time',round(time.monotonic()-turn.start,2))
