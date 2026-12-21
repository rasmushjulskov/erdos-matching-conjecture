"""One affine certificate for a uniform bound on the first projection.

All coefficients appearing in the proof are explicit. This program only
checks small scalar and determinant inequalities. Python standard library.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import floor, comb, factorial

from inputs import at_point, on_line, corner_pair
from dyadic import Ring, SCALE

TABLE = (
    (735, 271, -105, 726, 115, 133, 1344, 125, 1349, 25, 1779, 1, 3627, 4411, 37, 10),
    (202, 173, -146, -18, -240, 636, 730, -124, 230, -741, 1114, 2735, 194, 821, 264, 382),
    (-1105, 1078, 323, -980, -245, 68, -2, -206, 100, 116, 219, 0, 245, 131, -22, 1),
    (6284, -6365, -338, 6446, 334, -90, -52, 119, 330, -10, 317, 0, 0, 0, 0, 0),
)
DEN = 2000


def pencil(p, z, table=TABLE):
    x,y,b,B,diff = (p[k] for k in ('x','y','b','B','change'))
    a,A = 1-b,1-B
    rho = x/(1-x*y)
    c = x*(1-y)/(1-2*x*y)
    d = x*(1-2*y)/(1-3*x*y)
    e0 = b*y/(1-y+b*y)
    F = B/(1-y+B*y)
    e = e0+(1-e0)*z
    v0 = (1+x-2*x*y)*(1-y)*(1-B*x*y)*(1-B*x*y)/(
          (1+x)*(1-x*y)*(1-y+b*y)*(1-y+b*y))
    g,h,u = a+b*e, a*(1-e), -diff*(1-e)/b
    l,t,w,P,R,S,j,k,G,H,beta,gamma,c0,c1,f0,f1 = (
        (a0+2*x*a1+3*y*a2+e*a3)/DEN for a0,a1,a2,a3 in zip(*table,strict=True))
    cd,cv = c0+z*(c1-c0), f0+z*(f1-f0)
    # The independent coordinates are (T/b,V).
    Z = -2*b*G, -(1-c)*R-(w+k-B*j)/(1+c), -(1-c)*S
    lam = (1-c*c)*P+(1+c)*Z[0]+2*(t-b*j)
    r = Z[1]+B*G+b*H-(beta+rho*b*gamma)/2
    s = B*H+(rho*A*gamma+Z[2])/2
    R0 = P,R,S
    weight = tuple((c-c*d)*m-n for m,n in zip(R0,Z))
    cost = tuple(c*c*m-c*n for m,n in zip(R0,Z))
    def matrix(d1,d2,extra=()):
        i,o = t-d1/2,w-d2/2
        M = ((l,i,o),(i,P,R),(o,R,S))
        if not extra:
            return M
        return tuple(v+(h0,) for v,h0 in zip(M,extra))+(extra,)
    W = matrix(1+rho*B,-rho*A*B/b)
    D = matrix(-rho*A,rho*A*A/b,(j+u/2,G,H,cd))
    V = matrix(0*x,0*x,(k+u/2,r,s,cv))
    M = ((weight[0],weight[1]),(weight[1],weight[2]))
    Cgg,Cgw,Cww = g*(1-g),h*(1-g),(1-y)*(1-x*y)*h*(1-h)
    C = ((A*A*Cgg+2*A*B*Cgw+B*B*Cww)/(b*b),
         (A*(Cgg-Cgw)+B*(Cgw-Cww))/b, Cgg-2*Cgw+Cww)
    gap = h-l-lam
    slack = (gap*v0*11/10 - (cost[0]*C[0]+2*cost[1]*C[1]+cost[2]*C[2])
             - (1-g)*cd-e*cv-beta*u*e-gamma*(1-F-h)*e)
    return (beta,gamma,gap), (M,W,D,V), slack


def cubic(a,b,c,d):
    """Samples at 0, 1/3, 2/3 and 1 to Bernstein coefficients on both halves."""
    i,j = 27*b-8*a-d,27*c-a-8*d
    u,v = (2*i-j)/18,(2*j-i)/18
    return (a,(a+u)/2,(a+2*u+v)/4,(a+3*(u+v)+d)/8,
            (d+2*v+u)/4,(d+v)/2,d)


def leading(M):
    """Return all leading principal minors by signed row expansion."""
    @lru_cache(None)
    def det(cols):
        if not cols:
            return 1
        row = M[len(cols)-1]
        return sum((-1)**i*row[j]*det(cols[:i]+cols[i+1:]) for i,j in enumerate(cols))
    return [det(tuple(range(k-1,-1,-1))) for k in range(1,len(M)+1)]


def signs(p,table=TABLE):
    a,b,c,d = [pencil(p,Q(i,3),table) for i in range(4)]
    out = list(a[0]+d[0])+list(cubic(a[2],b[2],c[2],d[2]))
    for M in a[1]+d[1]:
        out.extend(leading(M))
    assert len(out)==39
    return out


def lower(v):
    if isinstance(v,Q):
        return v
    # Change from powers to the Bernstein basis on [0,1] or [0,1]^2.
    # Denominators d! are shared per axis.
    d = v.ring.degree
    f = factorial(d)
    m = d if v.ring.dim==2 else 0
    def coeff(i,k):
        return comb(i,k)*factorial(k)*factorial(d-k)
    w = min(sum(z*coeff(i,k)*(coeff(j,l) if m else 1)
                for z,(k,l) in zip(v.a,v.ring.powers))
            for i in range(d+1) for j in range(m+1))
    return (Q(w,f**v.ring.dim)-v.error)/SCALE


def chart():
    for k in range(3,25):
        for r in range(3,24):
            yield "grid",(k,r),at_point(k,r)
    t = Q(1,24)
    R = Ring(1,6)
    for axis,n in [('x',24),('y',25)]:
        for i in range(3,n):
            yield axis,i,on_line(R,axis,i,Q(0),t)
    S = Ring(2,6)
    x,y = (S.variable(i,Q(0),t) for i in range(2))
    b,B,diff = corner_pair(x,y)
    yield "corner",(),dict(x=x,y=y,b=b,B=B,change=diff)


def check():
    counts = {}
    low = {}
    for kind,key,p in chart():
        vals = list(map(lower,signs(p)))
        if min(vals) <= 0:
            raise ArithmeticError((kind,key,vals.index(min(vals)),min(vals)))
        counts[kind] = counts.get(kind,0)+1
        low[kind] = min(low.get(kind,Q(1)),min(vals))
    assert counts=={'grid':462,'x':21,'y':22,'corner':1}
    for kind,n in counts.items():
        print(kind,n,'lower bound x 10^12',floor(low[kind]*10**12))
    print('PASS 60 integers, 39 signs on each of 506 domains')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    check()
