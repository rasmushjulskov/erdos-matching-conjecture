import os,sys,sqlite3,json
from pathlib import Path
w,k,d=[Path(os.environ[i]) for i in ['W','K','D']]
sys.path.insert(0,str(d))
import instances,ledger,prepare
from estimate import load
x=k/'input'
source=w/'reach5/application'
for n in ['modules','extra','delegated','providers','cuts','roots']:
 (x/n).write_bytes((source/n).read_bytes())
db=sqlite3.connect((w/'reach5/names.sqlite').as_uri()+'?mode=ro',uri=True)
info=ledger.name_inventory(db.execute("SELECT name,kind FROM inventory ORDER BY name"))
pins=load(d/'pins.json')
assert all(info[f]==pins['matching'][f] for f in info)
with (x/'names').open('w') as stream:
 for name, in db.execute("SELECT name FROM inventory WHERE part='application' AND kind='thm' ORDER BY name"):
  print(name,file=stream)
print('names',info,prepare.digest(x/'names'))
db.close()
print('index',prepare.digest(x/'index.json'),flush=True)
instances.collect(x,(x/'modules').read_text().splitlines())
