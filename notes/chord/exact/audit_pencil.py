"""Adversarial and algebraic checks for the four-observation proof."""
from fractions import Fraction as Q
from itertools import product
from math import comb

from dyadic import Ring, Enclosure, SCALE
from inputs import at_point
from pencil import TABLE, pencil, signs, leading, lower, chart


def schur(m):
    assert all(x==tuple(y) for x,y in zip(m,zip(*m)))
    out = []
    total = Q(1)
    while m:
        p = m[0][0]
        assert p>0
        total *= p
        out.append(total)
        m = [[r[i]-r[0]*h/p for i,h in enumerate(m[0][1:],1)] for r in m[1:]]
    return out


def evaluate(c,x):
    work = list(c)
    while len(work)>1:
        work = [(1-x)*a+x*b for a,b in zip(work,work[1:])]
    return work[0]


def checks():
    n = m = 0
    for k,r in product((3,4,5,12,24,51,200),(3,4,5,13,23,48)):
        p = at_point(k,r)
        vals = signs(p)
        start,end = pencil(p,Q(0)),pencil(p,Q(1))
        for i in range(9):
            z = Q(i,8)
            xs,ms,v = pencil(p,z)
            assert all(x==(1-z)*a+z*b for x,a,b in zip(xs,start[0],end[0],strict=True))
            for M,M0,M1 in zip(ms,start[1],end[1],strict=True):
                for a,b,c in zip(M,M0,M1,strict=True):
                    assert all(u==(1-z)*v+z*w for u,v,w in zip(a,b,c,strict=True))
                assert schur(M)==leading(M)
                n+=len(M)
            t = int(i>4)
            assert v==evaluate(vals[6+3*t:10+3*t],2*z-t)
            m+=1
    print('PASS',n,'principal minors,',m,'rational interpolations and matrix segments')


def tensor():
    # Evaluate each basis element at 0,1/8,...,1. For the conversion,
    # use the binomial identity t^k=t^k (t+(1-t))^(d-k).
    d=6
    x=[Q(i,8) for i in range(9)]
    count=0
    for dim in [1,2]:
        R=Ring(dim,d)
        for j0 in range(len(R.powers)+2):
            a=[int(j0==j)-int(j0==len(R.powers))+(-1)**j*(j+1)*int(j0==len(R.powers)+1)
               for j in range(len(R.powers))]
            w=Enclosure(R,a,7)
            def f(i,k):
                return Q(comb(d-k,i-k),comb(d,i)) if i>=k else Q(0)
            b=[[sum(s*f(i,k)*f(j,l) for s,(k,l) in zip(a,R.powers))
                for i in range(d+1)] for j in range(d+1)]
            assert lower(w)*SCALE+7==min(min(row)for row in b)
            for u in x:
                c=[evaluate(z,u) for z in b]
                for v in x:
                    assert evaluate(c,v)==sum(q*u**i*v**j for q,(i,j) in zip(a,R.powers))
                    count+=1
    print('PASS',count,'independent Bernstein evaluations')


def point_tails():
    n=0
    for kind,key,p in chart():
        if kind=='grid':
            continue
        coords = {'x':(25,key),'y':(key,24),'corner':(25,24)}
        k,r=coords[kind]
        a=signs(at_point(k,r))
        b=signs(p)
        for u,w in zip(a,b,strict=True):
            assert abs(sum(w.a)-u*SCALE)<=w.error
            n+=1
    print('PASS',n,'enclosures at outer integer endpoints')


def tamper():
    # Reducing a coefficient, swapping the two multiplier
    # coordinates or mistaking 2x,3y for x,y must change a checked sign.
    p = at_point(3,3)
    bad = []
    for i,j in [(0,0),(0,3),(0,5),(0,12),(0,13),(0,14),(1,11)]:
        t = [list(r) for r in TABLE]
        t[i][j] -= 2000
        bad.append(t)
    for i,j in [(2,1),(8,9),(10,11)]:
        t = [list(r) for r in TABLE]
        for row in t:
            row[i],row[j] = row[j],row[i]
        bad.append(t)
    bad.append([TABLE[0],[Q(n,2) for n in TABLE[1]],[Q(n,3) for n in TABLE[2]],TABLE[3]])
    for i,t in enumerate(bad):
        if i==9:
            assert min(signs(p,t))>0
            assert signs(at_point(4,3),t)[12]<-Q(88,1000)
        else:
            assert min(signs(p,t))<0,i
    print('PASS',len(bad),'coefficient and scale errors rejected on (3,3) or (4,3)')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    tamper()
    checks()
    tensor()
    point_tails()
