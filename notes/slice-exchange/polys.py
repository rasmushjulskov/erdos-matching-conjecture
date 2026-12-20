"""Small rational-function wrapper around FLINT's exact univariate arithmetic."""
from flint import fmpq as Q, fmpq_poly as P
from math import comb


class Rat:
    __slots__ = ('a','b')
    def __init__(self,a,b=1):
        if isinstance(a,Rat) and b==1:
            self.a,self.b=a.a,a.b
            return
        a,b = P(a),P(b)
        if not b:
            raise ZeroDivisionError
        if not a:
            self.a,self.b=P(0),P(1)
            return
        if b.degree()>=1 and a.degree()>=1:
            g=a.gcd(b)
            if g.degree()>0:
                a,b=a//g,b//g
        factor = b[0] or b[b.degree()]
        if factor!=1:
            a,b=a/factor,b/factor
        self.a,self.b=a,b

    def __neg__(self):
        return Rat(-self.a,self.b)
    def __add__(self,u):
        if isinstance(u,Rat):
            if self.b==u.b:
                return Rat(self.a+u.a,self.b)
            return Rat(self.a*u.b+u.a*self.b,self.b*u.b)
        if type(u) in (int,Q):
            return Rat(self.a+self.b*u,self.b)
        return NotImplemented
    __radd__=__add__
    def __sub__(self,u):
        return self+(-u)
    def __rsub__(self,u):
        return -self+u
    def __mul__(self,u):
        if isinstance(u,Rat):
            return Rat(self.a*u.a,self.b*u.b)
        if type(u) in (int,Q):
            return Rat(self.a*u,self.b)
        return NotImplemented
    __rmul__=__mul__
    def __truediv__(self,u):
        if isinstance(u,Rat):
            return Rat(self.a*u.b,self.b*u.a)
        if type(u) in (int,Q):
            return Rat(self.a,self.b*u)
        return NotImplemented
    def __rtruediv__(self,u):
        if type(u) in (int,Q):
            return Rat(self.b*u,self.a)
        return NotImplemented
    def __pow__(self,p):
        if p<0:
            return Rat(self.b**(-p),self.a**(-p))
        return Rat(self.a**p,self.b**p)
    def __bool__(self):
        return bool(self.a)
    def __eq__(self,v):
        return not (self-v)
    def __call__(self,q):
        return self.a(q)/self.b(q)
    def __repr__(self):
        return f'({self.a})/({self.b})'
    def deg(self):
        return (self.a.degree(), self.b.degree())


X=Rat(P([0,1]))


def positive_poly(p,left,right,depth=0):
    """Descartes test after t=(x-left)/(right-x), with bisection."""
    if p(left)<=0 or p(right)<=0:
        raise ArithmeticError((left,right,'endpoint',float(p(left)),float(p(right))))
    a = P([left,right])
    b = P([1,1])
    q,bt=P(0),P(1)
    for c in reversed(p.coeffs()):
        q=q*a+bt*c
        bt=bt*b
    if all(c>=0 for c in q.coeffs()):
        return 1
    if depth>=30:
        raise ArithmeticError('could not prove polynomial positivity')
    mid=(left+right)/2
    return positive_poly(p,left,mid,depth+1)+positive_poly(p,mid,right,depth+1)


def positive(p,right,left=Q(0)):
    p=Rat(p)
    sign=1 if p.b(left)>0 else -1
    return max(positive_poly(sign*f,left,right) for f in [p.a,p.b])


def solve_linear(A,b):
    """Exact square solve over Q(x)."""
    T=[[Rat(a) for a in row]+[Rat(t)] for row,t in zip(A,b)]
    for i in range(len(T)):
        j=next(j for j in range(i,len(T)) if T[j][i])
        T[i],T[j]=T[j],T[i]
        p=T[i][i]
        T[i]=[x/p for x in T[i]]
        for j in range(len(T)):
            if i==j or not T[j][i]: continue
            c=T[j][i]
            T[j]=[x-c*y for x,y in zip(T[j],T[i])]
    return [t[-1] for t in T]


def ldl(A):
    """Exact symmetric elimination, returning the pivots."""
    B = [[Rat(t) for t in row] for row in A]
    ans=[]
    for i in range(len(B)):
        p=B[i][i]
        ans.append(p)
        for j in range(i+1,len(B)):
            r=B[j][i]/p
            for k in range(j,len(B)):
                B[k][j] = B[j][k] = B[j][k]-r*B[i][k]
    return ans
