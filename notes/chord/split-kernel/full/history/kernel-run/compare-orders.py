"""Cross-check the independent reader on a closed collection of library pages."""
from pathlib import Path
import tempfile,sys
k=Path(__file__).parent.resolve()
x=Path('notes/chord/split-kernel/full')
sys.path.insert(0,str(x.resolve()))
import compose
import linear
from proof import require
from budget import Turn
class TestGraph(compose.Graph):
    def finish(self,complete):
        out,labels=super().finish(complete)
        out["inventory"]=self.ledger.inventory()
        return out,labels

sample=linear.check(k,True)
compose.Graph=TestGraph
with tempfile.TemporaryDirectory(dir=k) as temp:
    root=Path(temp)
    for sub in ('input','proof','assign','transfers','peers','assignment.json'):
        (root/sub).symlink_to(k/sub)
    one=compose.reconstruct(root,Turn(k),root,True,['library-%03d'%i for i in range(5)])
require(one["missing"]==0, "library missing a proof")
keys=set(sample)&set(one)-{"status"}
for field in keys: require(one[field]==sample[field],"unequal "+field)
print("Same",sorted(keys),"for",one["owners"],"owners",one["inventory"],flush=True)
