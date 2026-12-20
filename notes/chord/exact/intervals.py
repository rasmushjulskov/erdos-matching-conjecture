"""Dyadic intervals and sign checks for the three-row Schur matrices."""
from fractions import Fraction as Q
from math import isqrt

from univariate import hints, negative, plus, scaled, times, trim


S = 1 << 56


def ceil_ratio(n,d):
    assert d>0
    return -((-n)//d)


class I:
    __slots__ = ('a','b')

    def __init__(self,a,b):
        assert isinstance(a,int) and isinstance(b,int) and a<=b
        self.a, self.b = a,b

    @staticmethod
    def box(lo, hi=None):
        if hi is None:
            hi = lo
        assert lo<=hi
        return I(lo.numerator*S//lo.denominator,ceil_ratio(hi.numerator*S,hi.denominator))

    def __neg__(self):
        return I(-self.b,-self.a)

    def __add__(self,q):
        if type(q) is int:
            return I(self.a+q*S,self.b+q*S)
        return I(self.a+q.a,self.b+q.b)

    __radd__=__add__

    def __sub__(self,q):
        return self + (-q)

    def __rsub__(self,q):
        return q + (-self)

    def __mul__(self,q):
        if type(q) is int:
            a,b = q*self.a,q*self.b
            return I(min(a,b),max(a,b))
        v = (self.a*q.a,self.a*q.b,self.b*q.a,self.b*q.b)
        return I(min(v)//S,ceil_ratio(max(v),S))

    __rmul__=__mul__

    def inv(self):
        if self.a<=0:
            raise ArithmeticError("positive divisor needed")
        return I(S*S//self.b,ceil_ratio(S*S,self.a))

    def __truediv__(self,q):
        if type(q) is int:
            assert q>0
            return I(self.a//q,ceil_ratio(self.b,q))
        return self*q.inv()

    def __rtruediv__(self,q):
        return q*self.inv()

    def sqrt(self):
        assert self.b>=0
        return I(isqrt(max(0,self.a)*S),isqrt(self.b*S)+1)


def derivative(p):
    return trim([i*c for i,c in enumerate(p) if i])


def derivative_bound(p,q,d):
    """Use a sign, or a bound on the derivative from a coefficient ratio."""
    a = plus(times(derivative(p),q), negative(times(p,derivative(q))))
    b = times(q,q)
    n = max(len(a),len(b))-1
    u,v = scaled(a,d,n),scaled(b,d,n)
    if not u or min(u)>=0 or max(u)<=0:
        return 0
    assert len(v)==n+1 and min(v)>0
    return max(ceil_ratio(abs(i),j) for i,j in zip(u,v))


def horner(p,x,n):
    """Numerator over denominator(x)^n, permitting leading zeros."""
    a, b = x.numerator,x.denominator
    v,scale = 0,1
    for j in reversed(range(n+1)):
        v = v*a + (p[j]*scale if j<len(p) else 0)
        scale *= b
    return v


class Weights:
    def __init__(self,d):
        self.data = [(k,p,q,max(len(p),len(q))-1,derivative_bound(p,q,d))
                     for k,(p,q) in hints().items()]
        for _,p,q,n,L in self.data:
            coefs = scaled(q,d,n)
            assert coefs[0]>0 and min(coefs)>=0

    def enclose(self,l,h):
        out = {}
        for k,p,q,n,L in self.data:
            if L:
                x = (l+h)/2
                t = Q(horner(p,x,n),horner(q,x,n))
                e = (h-l)*L/2
                out[k] = I.box(t-e,t+e)
            else:
                p0,q0 = horner(p,l,n),horner(q,l,n)
                p1,q1 = horner(p,h,n),horner(q,h,n)
                assert q0>0 and q1>0
                out[k] = I(min(p0*S//q0,p1*S//q1),
                           max(ceil_ratio(p0*S,q0),ceil_ratio(p1*S,q1)))
        return out


def positive_definite(M):
    """Use the lower triangle and subtract all radii from the diagonal.

    Each successive integer matrix is the Schur complement multiplied
    by a positive pivot, so no division or square root is needed.
    """
    def entry(v):
        assert isinstance(v, I) or type(v) is int
        return I.box(v) if type(v) is int else v
    A = [[entry(M[max(i,j)][min(i,j)]) for j in range(len(M))] for i in range(len(M))]
    B = [[v.a+v.b for v in row] for row in A]
    for i,row in enumerate(A):
        B[i][i] -= sum(v.b-v.a for v in row)
    while B:
        p = B[0][0]
        if p<=0:
            return False
        B = [[p*v-r[0]*b for v,b in zip(r[1:],B[0][1:])] for r in B[1:]]
    return True
