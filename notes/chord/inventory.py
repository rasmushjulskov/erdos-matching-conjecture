"""Combine checked signs with a fresh reconstruction of both infinite ranges."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sys
import time

from flint import ctx
from standalone import BULK, BINS, REGIONS, check


class Cover:
    def __init__(self):
        self.grid = set()
        self.ranges = defaultdict(list)
        self.boxes = []
        self.smallest = None
        self.count = 0

    def add(self, shape, margin):
        assert margin>0
        self.count += 1
        self.smallest = min(float(margin),self.smallest or float('inf'))
        axis,*a = shape
        if axis=='grid':
            assert tuple(a) not in self.grid
            self.grid.add(tuple(a))
        elif axis in ('x','y'):
            i,start,end = a
            assert start>=24 and (end is None or start<=end)
            self.ranges[axis,i].append((start,end))
        else:
            assert axis=='rect'
            self.boxes.append(tuple(a))

    def complete(self,name,kind):
        four = kind in ('four','all')
        general = kind!='four'
        rows = [4]*four+list(range(5,25))*general
        assert self.grid==set(product(rows,range(3,24)))
        axes = {('y',k) for k in rows}
        if general:
            axes.update(('x',r) for r in range(3,24))
        assert set(self.ranges)==axes
        for key in axes:
            first = 24
            for a,b in sorted(self.ranges[key],key=lambda t:t[0]):
                assert a==first,(key,a,first)
                first = b+1 if b is not None else None
            assert first is None,(key,first)
        if general:
            self.rectangle_check()
        else:
            assert not self.boxes
        n = len(self.grid)
        print('complete',kind,name,'grid',n,'lines',self.count-n-len(self.boxes),
              'rectangles',len(self.boxes),'minimum','%.12g'%self.smallest,flush=True)

    def rectangle_check(self):
        edges = sorted({x for a,b,_,_ in self.boxes for x in (a,b)})
        assert edges[0]==0 and edges[-1]==Q(1,24)
        for left,right in zip(edges,edges[1:]):
            # A rectangle covering a point in the interior spans this whole slab.
            v = Q(0)
            for c,d in sorted((c,d) for a,b,c,d in self.boxes if a<=left and right<=b):
                assert c==v and c<d,(left,right,c,d,v)
                v = d
            assert v==Q(1,24),(left,right,v)


def verify(kind,roots):
    regions={'four':REGIONS,'all':REGIONS,'bulk':BULK,'star':tuple(BINS)}[kind]
    total = 0
    start = time.perf_counter()
    for name in regions:
        cover = Cover()
        paths = sorted(f for root in roots for f in (root/name).glob('*.wtn'))
        assert paths, name
        for i,path in enumerate(paths,1):
            try:
                with path.open('rb') as f:
                    label,shape,gap = check(f)
                assert label==name
                cover.add(shape,gap)
            except Exception:
                print('rejected',path,flush=True)
                raise
            if i%100==0:
                print('progress',name,i,len(paths),round(time.perf_counter()-start,1),flush=True)
        cover.complete(name,kind)
        total+=cover.count
    assert not {'numpy','scipy','clarabel'}.intersection(sys.modules)
    print('PASS solver-free',kind,total,'strict signs and exact coverage',
          round(time.perf_counter()-start,1),flush=True)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    ctx.prec = 160
    verify(sys.argv[1],[Path(x) for x in sys.argv[2:]])
