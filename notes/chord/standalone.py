"""Read raw factors and prove strict signs without a numerical optimizer.

The reader accepts no formulas, bounds, residuals or signs from disk. It
derives the exact system and all region choices from the parameters.
Its only third-party dependency is python-flint.
"""
from array import array
from fractions import Fraction as Q
from functools import lru_cache
from math import ceil, floor, isfinite
from pathlib import Path
import sys

from flint import fmpq, arb, ctx

from bounds import Bounds, strengthen, validate
from corner import Rectangle
from integer import cost, terms, matrix_weights, F
from literal import param
from marked import BINS, Marked
from model import Chord
from segments import Segment, ball


BULK = ('low','high','middle','far')
REGIONS = BULK + tuple(BINS)


class Four(Marked):
    def minimum_mass(self):
        return Q(1,25)

    def operator_square(self):
        return self.x**2


@lru_cache(maxsize=3)
def system(name,area):
    assert name in REGIONS and area in ('four','grid','x','y','corner')
    special = area=='four'
    both = area=='corner'
    if name in BINS:
        if special:
            m = Four(name,exterior=Q(1,30))
        else:
            m = Marked(name,exterior=Q(1,20) if area in ('y','corner') else Q(1,25))
    else:
        m = Chord(name,options='V' if both and name=='low' else '')
    if not special:
        cap = Q(7,6) if both and name!='far' else Q(4,3)
        v = {'low':Q(1),'high':Q(9,5),'middle':Q(8,5),'far':Q(5,4),'star':Q(5,4)}
        m.limits = cap,v[m.region]
        strengthen(m,'core')
    return m.system


def factors(f,s,degree,dim,radius=Q(1)):
    """Read exactly the dimensions prescribed by the matrix inequalities."""
    a = array('d')
    a.frombytes(f.read())
    if sys.byteorder!='little':
        a.byteswap()
    assert a.itemsize==8
    for z in a:
        if not isfinite(z):
            raise ArithmeticError('nonfinite factor')
    it = iter(a)
    mul = [float(radius**i) for i,j in terms(degree,dim)]
    w = [[],[]]
    for _,_,d in s.blocks:
        if d<2:
            w[d].append([next(it)*h for h in mul])
        else:
            w.append([[[next(it)*h for _ in range(d)] for _ in range(d)] for h in mul])
    assert next(it,None) is None
    return w


def rational_point(s,k,r,fac):
    """Exact substitution of binomial counts and integer Gram matrices."""
    def rat(q):
        return fmpq(q.numerator,q.denominator)
    coefs=s.graph.evaluate(param(k,r),rat)
    validate(s.model,lambda i:coefs[i])
    assert all(isinstance(z,fmpq) for z in coefs)
    weights = [w[0] for w in matrix_weights(s,fac,0,1,1)]
    residue = [fmpq(0) for _ in range(s.ncols)]
    for i,j,ix in s.indices:
        residue[j] += weights[i]*coefs[ix]
    bounds=Bounds(s.model).all()
    return (-residue[0]-sum(abs(v)*b for v,b in zip(residue[1:],bounds[1:])))/(F*F)


def interval(s,seg,h,d,order,fac):
    vals = seg.expand(s.graph,order)
    coefs = [[v[i]*ball(h**i) for v in vals] for i in range(order+1)]
    # Only the last coefficient is a Lagrange enclosure. Its radius and
    # every other rounding error are charged at the original column bound.
    return -cost(s,coefs,[arb(0)]*len(vals),fac,d,order+1,1)[0]


def check(f):
    fmt,kind,name,*args = f.readline(512).decode('ascii').split()
    assert fmt=='chord1' and name in REGIONS
    if kind=='point':
        k,r = map(int,args)
        assert k>=4 and r>=3 and (k<=24 or r<=23)
        area = 'four' if k==4 else 'x' if k>24 else 'y' if r>23 else 'grid'
        s=system(name,area)
        gap = rational_point(s,k,r,factors(f,s,0,1))
        if k<=24 and r<=23:
            shape = ('grid',k,r)
        elif r>=24:
            shape = ('y',k,r,r)
        else:
            shape = ('x',r,k-1,k-1)
    elif kind=='line':
        axis,other,m,h,t,d,order = args
        m,h,t = map(Q,(m,h,t))
        other,d,order = map(int,(other,d,order))
        assert (axis=='x' and 3<=other<=23) or (axis=='y' and 4<=other<=24)
        assert 0<t<=1 and h>0 and 0<=m-h and m+h<=Q(1,24)
        assert 0<=d<order<=20
        s = system(name,'four' if axis=='y' and other==4 else axis)
        gap = interval(s,Segment(axis,other,m,h),t,d,order,factors(f,s,d,1,t))
        first = ceil(1/(m+t*h))
        last = floor(1/(m-t*h)) if m>t*h else None
        shape = (axis,other,first,last)
    elif kind=='rect':
        a,b,c,e,d,order = args
        box = Rectangle(*map(Q,(a,b,c,e)))
        d,order = int(d),int(order)
        assert 0<=d<order<=20
        s = system(name,'corner')
        fac = factors(f,s,d,2)
        coefs,err = box.expand(s.graph,order)
        gap = -cost(s,coefs,err,fac,d,order,2)[0]
        shape = ('rect',box.x0,box.x1,box.y0,box.y1)
    else:
        raise ValueError(kind)
    if not gap>0:
        raise ArithmeticError((name,shape,'sign',gap))
    return name,shape,gap


def run(files):
    for path in files:
        with path.open('rb') as f:
            name,shape,gap=check(f)
        print('checked',name,*shape,'%.12g'%float(gap),flush=True)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    ctx.prec = 160
    if len(sys.argv)<2:
        raise ValueError('Provide factors to check')
    for key in sys.argv[1:]:
        p = Path(key)
        paths = sorted(p.rglob('*.wtn')) if p.is_dir() else [p]
        if not paths:
            raise ValueError(key)
        run(paths)
    assert not {'numpy','scipy','clarabel'}.intersection(sys.modules)
