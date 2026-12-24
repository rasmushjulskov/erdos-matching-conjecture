"""Private scratch maintenance. Verify the receipts at both ends before deleting only completed input packets."""
import hashlib, json, os, re, sys, stat
from pathlib import Path
src=Path('notes/chord/split-kernel/full')
sys.path.insert(0,str(src.resolve()))
from routes import REMOTE, validate
from proof import require, key, load, digest
from peer import check_role,page_stamp
from audit import sealed
from plan import PLAN
base=Path('build/kernel-run').resolve()
peer=base/'workers/linux'
local=sys.argv[1] in ('inspect','apply')
assert sys.argv[1] in ('inspect','apply','remote')
worker=base if local else peer
data=base/'transfers'
assert data.resolve()==data
plan=load(worker/'input/plan.json.gz')
by={p['tag']:p for p in plan['pages']}
route=validate(plan,load(worker/'assignment.json')['allocation'])
approved='3e458467fbd824f0ed2b17f411bd43ecb83946de6984f743948bf67d98980de3'
release={}
if local:
    tags=[t for t in route['linux'] if t!=REMOTE and (data/(t+'.in')).is_file() and (base/'proof'/t/'origin.json').exists()]
else:
    pins=load(base/'assign'/('completed-'+sys.argv[2]+'.json'))
    require(key(pins)==sys.argv[2],'manifest')
    tags=list(pins)
assert tags and all(t in route['linux'] and t!=REMOTE and re.fullmatch('leaf-[0-9]{4}',t) for t in tags)
for t in tags:
    folder=worker/'proof'/t
    assert sealed(folder,by[t],PLAN)
    ready=load((data if local else peer)/'ready'/(t+'.json'))
    receipt=load(folder/'sealed.json')
    assert ready['tag']==t and ready['platform']==approved and ready['seal']==key(receipt)
    assert digest((data if local else peer)/(t+'.zip'))==ready['sha']
    source=load(data/(t+'.json'))
    old=load(folder/'input.json.gz')
    del old['scan']
    assert source['tag']==t and source['source']==old and old['plan']==PLAN
    if local:
        assert load(folder/'origin.json')['pin']==ready['sha']
        check_role(base,folder,t,'linux',page_stamp(base,folder,t,None),None)
    packet=data/(t+'.in')
    release[t]=[ready['seal'],ready['sha'],source['sha']]
    if not local and not packet.exists(): continue
    st=packet.lstat()
    assert stat.S_ISREG(st.st_mode) and st.st_nlink==1 and packet.resolve()==packet
    assert digest(packet)==source['sha']
sig=key(release)
if local:
    path=base/'assign'/('completed-'+sig+'.json')
    if not path.exists():path.write_text(json.dumps(release,sort_keys=True)+'\n')
    assert load(path)==release
else: assert pins==release
if sys.argv[1]!='inspect':
    assert sig==sys.argv[2] and sys.flags.optimize==0
    size=0
    for t in tags:
        packet=data/(t+'.in')
        if not packet.exists():continue
        assert packet.resolve()==packet and packet.is_file() and not packet.is_symlink() and digest(packet)==release[t][2]
        size+=packet.stat().st_size
        packet.unlink()
    print('retired packet bytes',size)
print(sig,len(tags))
