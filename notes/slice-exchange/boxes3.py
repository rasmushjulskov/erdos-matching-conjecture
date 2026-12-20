"""Dyadic outward-rounded boxes for the entire high-degree range."""
from flint import fmpz_mat
from math import isqrt
from polys import Q,P,Rat,positive
from tail3 import tail


SCALE=1<<46


class Iv:
    __slots__=('a','b')
    def __init__(self,a,b):
        self.a,self.b=a,b

    @staticmethod
    def box(a,b):
        assert a<=b
        return Iv(int((Q(a)*SCALE).__floor__()),int((Q(b)*SCALE).__ceil__()))

    def __neg__(self):
        return Iv(-self.b,-self.a)
    def __add__(self,q):
        if type(q) is int:
            return Iv(self.a+q*SCALE,self.b+q*SCALE)
        return Iv(self.a+q.a,self.b+q.b)
    __radd__=__add__
    def __sub__(self,q): return self+(-q)
    def __rsub__(self,q): return -self+q
    def __mul__(self,q):
        if type(q) is int:
            a,b=self.a*q,self.b*q
            return Iv(min(a,b),max(a,b))
        t=self.a*q.a,self.a*q.b,self.b*q.a,self.b*q.b
        return Iv(min(t)//SCALE,-(-max(t)//SCALE))
    __rmul__=__mul__
    def __truediv__(self,q):
        if type(q) is int:
            assert q>0
            return Iv(self.a//q,-(-self.b//q))
        return self*(1/q)
    def __rtruediv__(self,q):
        assert self.a>0 and type(q) is int and q>0
        v=q*SCALE*SCALE
        return Iv(v//self.b,-(-v//self.a))
    def sqrt(self):
        return Iv(isqrt(max(0,self.a)*SCALE),isqrt(self.b*SCALE)+1)
    def __repr__(self):
        return f'[{self.a/SCALE:.4g},{self.b/SCALE:.4g}]'


def majorize(w,D):
    """Prove monotonicity on [0,1/D] or use a certified Lipschitz bound."""
    out={}
    for k,f in w.items():
        g=Rat(f.a.derivative()*f.b-f.a*f.b.derivative(), f.b*f.b)
        if not g:
            out[k]=0
            continue
        try:
            positive(g if g(Q(0))>0 else -g,Q(1,D))
            out[k]=0
        except ArithmeticError:
            L=1
            while True:
                try:
                    positive(L+g,Q(1,D))
                    positive(L-g,Q(1,D))
                    out[k]=L
                    break
                except ArithmeticError:
                    L*=2
    return out


def bounds(w,lip,a,b):
    v={}
    for k,f in w.items():
        if lip[k]:
            r=lip[k]*(b-a)/2
            y=f((a+b)/2)
            v[k]=Iv.box(y-r,y+r)
        else:
            c,e=f(a),f(b)
            v[k]=Iv.box(min(c,e),max(c,e))
    return v


def posint(M):
    return all(fmpz_mat([r[:i] for r in M[:i]]).det()>0 for i in range(1,len(M)+1))


def positive_box(M,full=False):
    """2*SCALE times centre and radii. First use a diagonal lower bound,
    then, if requested, use the 32 possible orthants up to a common sign."""
    mid=[[t.a+t.b if isinstance(t,Iv) else 2*t*SCALE for t in r] for r in M]
    rad=[[t.b-t.a if isinstance(t,Iv) else 0 for t in r] for r in M]
    n=len(M)
    if posint([[v-(sum(rad[i]) if i==j else 0) for j,v in enumerate(r)] for i,r in enumerate(mid)]):
        return True
    if not full:
        return False
    for bit in range(1<<(n-1)):
        A=[[v+(1 if ((bit>>i)^(bit>>j))&1 else -1)*rad[i][j]
            for j,v in enumerate(r)] for i,r in enumerate(mid)]
        if not posint(A):
            return False
    return True


def boxes(w,D,full=False):
    lip=majorize(w,D)
    count=0
    worst=0
    U=Q(1,2**D)
    u=Iv.box(-U,U)
    def check(a,b,c,e,depth=0):
        nonlocal count,worst
        count+=1
        worst=max(worst,depth)
        lo,hi=a*c,b*e
        x=Iv.box(lo,hi)
        y=Iv.box(a,b)
        z=Iv.box(c,e)
        s=((1-y)*(2-y)/2).sqrt()
        W=bounds(w,lip,lo,hi)
        try:
            T=tail(W,x,y,z,u,s)
            if positive_box(T,full):
                return 1
        except AssertionError:
            # A large enclosing box may fail to separate a divisor from zero.
            pass
        if depth>=30:
            raise ArithmeticError((a,b,c,e,T))
        if (b-a)*(1+12*e)>12*(e-c)*b+(e-c):
            return check(a,(a+b)/2,c,e,depth+1)+check((a+b)/2,b,c,e,depth+1)
        return check(a,b,c,(c+e)/2,depth+1)+check(a,b,(c+e)/2,e,depth+1)
    answer=check(Q(0),Q(1),Q(0),Q(1,D))
    print('d >=',D,'verified, boxes',answer,'maximum depth',worst)
    return answer


if __name__=='__main__':
    from cert3 import build
    import sys
    w=build()[0]
    boxes(w,int(sys.argv[1]),'full' in sys.argv)
