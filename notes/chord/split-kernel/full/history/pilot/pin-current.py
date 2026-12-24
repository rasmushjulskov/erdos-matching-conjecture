from pathlib import Path
import json
d=Path("notes/chord/split-kernel")
w=Path("build/split-kernel")
r=json.loads((w/'reach5/inventory.json').read_text())
assert r['slots']==2704 and r['modules']==11179 and r['helper_copies']==702 and r['status']=='INVENTORY ONLY'
assert r['root']=='Erdos1020.Stamp.Dispatch.StampTheorem.erdos_1020'
f=d/'pins.json'
allpins=json.loads(f.read_text())
assert r['sample']['inventory']==allpins['sample_inventory']
allpins['matching']={k:r[k] for k in ['theorem_names_sha256','declaration_names_sha256','kinds']}
f.write_text(json.dumps(allpins,sort_keys=True,indent=2)+'\n')
