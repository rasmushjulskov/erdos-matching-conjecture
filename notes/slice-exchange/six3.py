"""The fixed six-coordinate matrix also handles degrees one and two."""
from pathlib import Path
import json

from polys import Q,Rat,X,ldl,positive
from slice3 import ratio
from fixed3 import Quad
from tail3 import tail
from variation3 import rebuild


def vector(d):
    r = 1/X
    n,t = 3*r-1,r-1
    def coeff(a,b=None):
        if b is None:
            mu = 1-(n-a)*(n-a-1)/(n*(n-1))
            gamma = (n-1)*(1-mu)/(n-2)
            return gamma if d==1 else 1-mu-2*gamma
        mu = 2*a*b/(n*(n-1))
        gamma = (b-(n-1)*mu)/(n-2)
        return gamma if d==1 else -mu-2*gamma
    return [coeff(r),coeff(t),coeff(r,r),coeff(r,t),coeff(t,r),coeff(t,t)]


def test(w,d):
    y = X*d
    Quad.delta = (1-y)*(2-y)/2
    s = Quad(0,1)
    u = (-1)**d*ratio(X,1,2-X,d)
    A = tail(w,X,y,Q(1,d),u,s)
    scale = [1,s,1,1,s,s]
    B = [[Quad(1)*entry*scale[i]*scale[j] for j,entry in enumerate(row)]
         for i,row in enumerate(A)]
    assert all(not q.b for row in B for q in row)
    B = [[q.a for q in row] for row in B]
    assert len(B)==6 and B==list(map(list,zip(*B)))
    v = vector(d)
    positive(v[0] if d==1 else -v[0],Q(1,3))
    assert all(not sum(a*b for a,b in zip(row,v)) for row in B)
    pivots = ldl([row[1:] for row in B[1:]])
    leaves = [positive(p,Q(1,3)) for p in pivots]
    assert len(leaves)==5
    print('PASS degree',d,'six-coordinate kernel, five positive pivots, leaves',*leaves)


def check():
    w = rebuild()
    filename = Path(__file__).resolve().parents[1]/'chord'/'exact'/'weights3.json'
    data = json.loads(filename.read_text())
    assert w=={k:Rat(num,den) for k,(num,den) in data.items()}
    for d in (1,2):
        test(w,d)
    return w


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    check()
