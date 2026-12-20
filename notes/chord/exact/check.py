"""Standard-library-only verifier for fixed and unbounded domains.

Run from the root with 'python3 -S notes/chord/exact/check.py ...'.
Shares the system of moment inequalities, with separate arithmetic,
construction of parameter approximations and coverage checks.
"""
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
from math import ceil, floor
import sys
import time

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))

from bounds import Bounds, strengthen
from marked import BINS, Marked
from model import Chord

from dyadic import Ring
from grams import weights
from inputs import at_point, on_line, on_rectangle
from limits import columns, validate
from sumcheck import test


BULK = ('low','high','middle','far')
STAR = tuple(BINS)


class Four(Marked):
    def minimum_mass(self):
        return Q(1,25)

    def operator_square(self):
        return self.x*self.x


@lru_cache(maxsize=3)
def system(name,area):
    assert name in BULK+STAR
    assert area in ('four','grid','x','y','corner')
    special = area == 'four'
    both = area == 'corner'
    if name in BINS:
        if special:
            m = Four(name,exterior=Q(1,30))
        else:
            m = Marked(name,exterior=Q(1,20) if area in ('y','corner') else Q(1,25))
    else:
        m = Chord(name,options='V' if both and name=='low' else '')
    if special:
        C, V = Q(5,2), Q(9,4)
    else:
        C = Q(7,6) if both and name!='far' else Q(4,3)
        V = {'low':Q(1),'high':Q(9,5),'middle':Q(8,5),
             'far':Q(5,4),'star':Q(5,4)}[m.region]
        m.limits = C,V
        strengthen(m,'core')
    caps = columns(m,C,V)
    assert caps == Bounds(m).all()
    return m.system,caps,C,V


def evaluate(file, verbose=False):
    start = time.perf_counter()
    with Path(file).open('rb') as f:
        fmt,kind,name,*args = f.readline(512).decode('ascii').split()
        assert fmt == 'chord1' and name in BULK + STAR
        payload = f.read()
    fraction = Q(1)
    if kind == 'point':
        k,r = map(int,args)
        assert k>=4 and r>=3 and (k<=24 or r<=23)
        area = 'four' if k==4 else 'x' if k>24 else 'y' if r>23 else 'grid'
        shape = ('point',k,r)
        dim,d,n = 1,0,0
        def parameters(R):
            return {key:R(q) for key,q in at_point(k,r).items()}
    elif kind == 'line':
        axis,other,a,h,t,deg,order = args
        a,h,fraction = map(Q,(a,h,t))
        other,d,n = map(int,(other,deg,order))
        assert (axis=='x' and 3<=other<=23) or (axis=='y' and 4<=other<=24)
        assert 0 < fraction <= 1 and h>0 and 0<=a-h and a+h<=Q(1,24)
        assert 0<=d<n<=20
        dim = 1
        radius = h*fraction
        shape = (axis,other,a-radius,a+radius)
        area = 'four' if axis=='y' and other==4 else axis
        def parameters(R):
            return on_line(R,axis,other,a,radius)
    elif kind == 'rect':
        a,b,c,h,deg,order = args
        a,b,c,h = map(Q,(a,b,c,h))
        d,n = int(deg),int(order)-1
        assert 0<=d<=n<20
        dim = 2
        area = 'corner'
        shape = ('rect',a,b,c,h)
        def parameters(R):
            return on_rectangle(R,a,b,c,h)
    else:
        raise ValueError(kind)

    s,caps,C,V = system(name,area)
    t0 = time.perf_counter()
    gram = weights(s,payload,dim,d,fraction)
    t1 = time.perf_counter()
    # Increasing the approximation degree is always allowed.
    attempts = (0,) if kind=='point' else (n,n+2,n+4,n+6)
    for degree in attempts:
        R = Ring(dim,degree)
        try:
            values = s.graph.evaluate(parameters(R), R)
            validate(s.model,values,C,V)
        except ArithmeticError:
            if degree==attempts[-1]:
                raise
            continue
        t2 = time.perf_counter()
        gap = test(s,values,gram,caps,dim,d,degree)
        if verbose:
            t3 = time.perf_counter()
            print('times', [round(a-b,3) for a,b in [(t0,start),(t1,t0),(t2,t1),(t3,t2)]],
                  'degree',degree,'gap x 10^15',floor(gap*10**15),flush=True)
        if gap>0:
            return name,shape,gap,degree
    raise ArithmeticError((file,'could not certify strict sign'))


def run(files):
    for file in files:
        name,shape,gap,d = evaluate(file,True)
        print('PASS', name, *shape, 'degree', d, 'gap x 10^15', floor(gap*10**15),flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    assert len(sys.argv)>1
    run(sys.argv[1:])
