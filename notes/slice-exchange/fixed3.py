"""One-variable exact verification for d=3,...,D-1, all r>=d."""
from polys import Q,Rat,X,ldl,positive
from slice3 import ratio
from tail3 import tail


class Quad:
    """a+b sqrt(delta). The radicand is common to one fixed degree."""
    delta=None
    __slots__=('a','b')
    def __init__(self,a,b=0):
        self.a,self.b=Rat(a),Rat(b)
    def __neg__(self):
        return Quad(-self.a,-self.b)
    def __add__(self,q):
        if not isinstance(q,Quad): return Quad(self.a+q,self.b)
        return Quad(self.a+q.a,self.b+q.b)
    __radd__=__add__
    def __sub__(self,q): return self+(-q)
    def __rsub__(self,q): return -self+q
    def __mul__(self,q):
        if not isinstance(q,Quad): return Quad(self.a*q,self.b*q)
        return Quad(self.a*q.a+self.delta*self.b*q.b,self.a*q.b+self.b*q.a)
    __rmul__=__mul__
    def __truediv__(self,q):
        if isinstance(q,Quad):
            assert not q.b
            q=q.a
        return Quad(self.a/q,self.b/q)


def fixed(d,w):
    x=X
    y=x*d
    delta=(1-y)*(2-y)/2
    Quad.delta=delta
    u=(-1)**d*ratio(x,1,2-x,d)
    A=tail(w,x,y,Q(1,d),u,Quad(0,1))
    # Multiply H coordinates by sqrt(delta). In LDL this multiplies exactly
    # their pivots by delta. Strip it off to test the original closed interval.
    h=[False,True,False,False,True,True]
    B=[]
    for i,r in enumerate(A):
        row=[]
        for j,q in enumerate(r):
            if not isinstance(q,Quad):
                q=Quad(q)
            if h[i]!=h[j]:
                assert not q.a
                row.append(delta*q.b)
            else:
                assert not q.b
                row.append(q.a*(delta if h[i] else 1))
        B.append(row)
    pivots=[p/(delta if b else 1) for p,b in zip(ldl(B),h)]
    return [positive(p,Q(1,d)) for p in pivots]


if __name__=='__main__':
    from cert3 import build
    import sys
    w=build()[0]
    for i in range(3,int(sys.argv[1])):
        print('d',i, fixed(i,w))
