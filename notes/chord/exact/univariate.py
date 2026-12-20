"""Integer polynomials in z = r - 3 and fractions with positive linear divisors."""
from collections import Counter
from functools import cache
from itertools import zip_longest
from math import comb, lcm
from pathlib import Path
import json


def trim(a):
    end = len(a)
    while end and not a[end-1]:
        end -= 1
    return tuple(a[:end])


def plus(a,b):
    return trim([i+j for i,j in zip_longest(a,b,fillvalue=0)])


def negative(a):
    return tuple(-i for i in a)


def times(a,b):
    if not a or not b:
        return ()
    c = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                c[i+j] += x*y
    return tuple(c)


def exact_divide(a,b):
    assert a and b and len(a)>=len(b) and b[-1]
    h = list(a)
    q = [0]*(len(a)-len(b)+1)
    for j in reversed(range(len(q))):
        q[j] = h[j+len(b)-1] // b[-1]
        for i,v in enumerate(b):
            h[i+j] -= q[j]*v
    assert not any(h) and times(q,b) == tuple(a)
    return tuple(q)


def scaled(p, start, degree):
    """(start+z)^degree times p(1/(start+z))."""
    assert len(p)<=degree+1
    b = [0]*(degree+1)
    for i,v in enumerate(p):
        for j in range(degree-i+1):
            b[j] += v*comb(degree-i,j)*start**(degree-i-j)
    return trim(b)


def positive(p):
    assert p and p[0]>0 and min(p)>=0, p


def hints():
    data = json.loads((Path(__file__).parent / 'weights3.json').read_text())
    assert len(data)==41
    assert all(type(v) is int for pair in data.values() for p in pair for v in p)
    return data


def weights():
    """Give all weights a common positive multiplier on r >= 3."""
    data = hints()
    den = data['Fgg'][1]
    assert len(den)==16
    out = {}
    for key,(a,b) in data.items():
        positive(scaled(b,3,len(b)-1))
        num = times(a,exact_divide(den,b))
        out[key] = scaled(num,3,18)
        if key[0] in 'QIN':
            positive(out[key])
    assert sum(k[0] in 'QIN' for k in out)==11
    return out


def determinant(M):
    """Laplace expansion along the final row of each square submatrix."""
    @cache
    def det(columns):
        i = len(columns)-1
        if i < 0:
            return (1,)
        value = ()
        for j,c in enumerate(columns):
            if M[i][c]:
                v = times(M[i][c],det(columns[:j]+columns[j+1:]))
                value = plus(value,negative(v) if (i+j)%2 else v)
        return value
    return det(tuple(range(len(M))))


class RF:
    """A polynomial divided by an integer and a multiset of positive linears."""
    __slots__ = ('p','integer','factors')

    def __init__(self,p,integer=1,factors=()):
        if isinstance(p,int):
            p = (p,) if p else ()
        assert isinstance(p,tuple) and integer>0
        self.p = p
        self.integer = integer if p else 1
        self.factors = factors if p else ()

    def extend(self,integer,factors):
        assert integer%self.integer==0
        p = times(self.p,(integer//self.integer,))
        extra = Counter(factors)
        extra.subtract(self.factors)
        assert all(m>=0 for m in extra.values())
        for q in extra.elements():
            p = times(p,q)
        return p

    def __add__(self,other):
        b = fraction(other)
        if not b.p:
            return self
        if not self.p:
            return b
        if self.integer==b.integer and self.factors==b.factors:
            return RF(plus(self.p,b.p),self.integer,self.factors)
        n,f = common([self,b])
        return RF(plus(self.extend(n,f),b.extend(n,f)),n,f)

    __radd__ = __add__

    def __neg__(self):
        return RF(negative(self.p),self.integer,self.factors)

    def __sub__(self,b):
        return self + (-b)

    def __rsub__(self,b):
        return b + (-self)

    def __mul__(self,other):
        b = fraction(other)
        return RF(times(self.p,b.p),self.integer*b.integer,self.factors+b.factors)

    __rmul__ = __mul__

    def __truediv__(self,other):
        b = fraction(other)
        assert b.integer==1 and not b.factors
        positive(b.p)
        if len(b.p)==1:
            return RF(self.p,self.integer*b.p[0],self.factors)
        assert len(b.p)==2
        return RF(self.p,self.integer,self.factors+(b.p,))

    def __rtruediv__(self,other):
        return fraction(other)/self


def fraction(x):
    return x if isinstance(x,RF) else RF(x)


def common(entries):
    n,f = 1,Counter()
    for a in entries:
        n = lcm(n,a.integer)
        f |= Counter(a.factors)
    return n,tuple(sorted(f.elements()))
