"""Exact regression tests for the standard-library verifier."""
from fractions import Fraction as Q
from itertools import product
from math import comb
from random import Random
from struct import pack, unpack
from types import SimpleNamespace

from dyadic import Ring, SCALE, powers
from grams import pack_gram, scale, F
from inputs import at_point, on_line, on_rectangle
from sumcheck import test
from verify import rectangle_cover, line_cover


def reject(fn,*args):
    try:
        fn(*args)
    except (AssertionError, ArithmeticError):
        return
    raise AssertionError(('accepted invalid input', fn, args))


def check_at(v, x, y, target):
    total = sum(a*x**i*y**j for (i,j),a in zip(v.ring.powers,v.a))
    assert abs(total - SCALE*target) <= v.error


def arithmetic():
    count = 0
    for degree in (1, 2, 4, 8):
        R = Ring(2,degree)
        x = R.variable(0,Q(-1,4),Q(1,3))
        y = R.variable(1,Q(1,8),Q(1,5))
        z = (x*y+x*x-1)/(2-x+y)
        for i,j in product(range(-4,5),repeat=2):
            u,v = Q(i,4),Q(j,4)
            a,b = Q(-1,4)+u/3,Q(1,8)+v/5
            check_at(z,u,v,(a*b+a*a-1)/(2-a+b))
            count += 1
        check_at(x.exp()*(-x).exp(),Q(2,3),Q(1),Q(1))
        reject(R.variable(0,Q(1,10),Q(1,10)).inverse)
    print("PASS",count,"rational values, four exponential products and zero-divisor rejections")


def parameter_check():
    count = 0
    def verify(k,r,data,x,y):
        nonlocal count
        p = at_point(k,r)
        for s,d,t in [(k,r,'b'),(k-1,r,'B'),(k,r-1,'bt'),(k-1,r-1,'Bt')]:
            g = Q(comb(s*(d-1),d),comb(s*d-1,d))
            h = Q(comb(s*(d-1),d-1),comb(s*d-1,d-1))
            assert p[t] == g/(1+g-h)
        assert set(p)==set(data)
        for key in p:
            check_at(data[key],x,y,p[key])
            count += 1

    R = Ring(1,9)
    for axis in ['x','y']:
        for other in range(3 if axis=='x' else 4,24 if axis=='x' else 25):
            data = on_line(R,axis,other,Q(1,48),Q(1,48))
            for j in (24,25,48,87,301):
                k,r = (j+1,other) if axis=='x' else (other,j)
                verify(k,r,data,Q(48,j)-1,Q(0))

    R = Ring(2,6)
    for a,b,c,d in [(0,1,0,1),(Q(2,3),1,Q(1,3),Q(2,3)),(0,Q(1,12),0,Q(1,6))]:
        data = on_rectangle(R,*[Q(x)/24 for x in (a,b,c,d)])
        for i,j in product([24,26,36,51,60,98,195,452],[24,36,48,55,72,155,512]):
            u,v = (2*Q(24,i)-a-b)/(b-a),(2*Q(24,j)-c-d)/(d-c)
            if abs(u)<=1 and abs(v)<=1:
                verify(i+1,j,data,u,v)
    print("PASS",count,"parameter enclosures against binomial counts")


def grams():
    rng = Random(1020)
    count = 0
    for dim, degree, n in product([1,2], [0,1,3,5], [1,2,7]):
        p = powers(dim,degree)
        r = [[rng.randrange(-2**60, 2**60) for _ in range(n*n)] for _ in p]
        out = list(pack_gram(r,n,dim,degree))
        assert len(out) == n*(n+1)//2
        q = powers(dim, 2*degree)
        ix = {e:i for i,e in enumerate(q)}
        for i in range(n):
            for j in range(i+1):
                direct = [0]*len(q)
                for (u,v),A in zip(p,r):
                    for (w,z),B in zip(p,r):
                        t = sum(A[i*n+l]*B[j*n+l] for l in range(n))
                        direct[ix[u+w,v+z]] += t if i==j else 2*t
                assert direct == out[i*(i+1)//2+j]
                count += len(q)
    for f in [0.,1.,-1.,2**-65,1.015625,1e-310,2**90]:
        bits, = unpack('<Q', pack('<d',f))
        for t in (Q(1),Q(3,8),Q(2,3)):
            assert scale(bits,F*t) == round(Q(f)*F*t)
    reject(scale,2047<<52,Q(1))
    print("PASS",count,"packed entries against direct Gram products and binary64 decoding")


def signs():
    # A two-variable residual, scaled as in the actual systems.
    model = SimpleNamespace(region="low", options="", ids={('v',):0})
    s = SimpleNamespace(indices=[(0,0,0),(0,1,1)], ncols=2, lookup={(0,):1}, model=model)
    R = Ring(2,2)
    x = R.variable(0,Q(0),Q(1))
    y = R.variable(1,Q(0),Q(1))
    gram = [[F**2]]
    def sign(a,b):
        return test(s, [a,b],gram,[1,3],2,0,2)

    assert sign(R(-4),x*y) == 1
    assert sign(R(-4).widen(Q(1)),x*y) == 0
    assert sign(R(-4),x*y+1) < 0
    assert sign(R(0),R(-1)) == Q(1,1000)
    assert sign(R(0),R(-1).widen(Q(1,1000))) < 0
    assert sign(R(-2),x*x-y*y) < 0
    print("PASS strict, zero and wrong signs, uncertainty costs and lower substitution")


def coverage():
    a,b,c,d = [Q(1,i) for i in (24,48,96,192)]
    line_cover([(b,a),(Q(0),Q(1,49))])
    reject(line_cover,[(b,a),(Q(0),Q(1,50))])
    reject(line_cover,[(b,a),(c,Q(1,49))])
    reject(line_cover,[(b,a),(Q(0),b)])
    good = [(0,b,0,c),(0,b,c,a),(b,a,0,a)]
    rectangle_cover(good)
    reject(rectangle_cover,good[1:])
    reject(rectangle_cover,good+good)
    reject(rectangle_cover,[(0,b,0,c),(0,b,d,a-d),(b,a,0,a)])
    print("PASS coverage including six deliberately invalid covers")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    arithmetic()
    parameter_check()
    grams()
    signs()
    coverage()
