import os,sys,tempfile
from pathlib import Path
sys.path.insert(0,os.environ['X'])
from budget import Turn
from compose import reconstruct
from peer import check_role,local_stamp,page_stamp
from proof import load,require,store
base=Path(os.environ['K'])
turn=Turn(base)
tags=['leaf-1077','leaf-1681','leaf-1689','leaf-1085','leaf-1007','leaf-0874']
with tempfile.TemporaryDirectory(dir=base,prefix='crosscheck-') as name:
 r=Path(name)
 for p in ['input','assign','assignment.json','peers','transfers']:
  (r/p).symlink_to(base/p)
 (r/'proof').mkdir()
 for t in tags:
  (r/'proof'/t).symlink_to(base/'proof'/t)
 with tempfile.TemporaryDirectory(dir=r) as scratch:
  summary=reconstruct(r,turn,Path(scratch),True,tags)
 require(summary['owners']==2203+2395*2+2203+1291+2898,'unexpected owners')
 store(base/'qa6.json',summary)
 f=r/'proof/leaf-1077'
 local=local_stamp(base/'input')
 linux=page_stamp(base,f,'leaf-1077',local)
 for who,s in [('one',linux),('linux',local)]:
  try:check_role(base,f,'leaf-1077',who,s,local)
  except ValueError:pass
  else:raise RuntimeError('accepted false origin')
 print('Cross-platform ledger checked. Both substituted worker stamps were rejected.')
