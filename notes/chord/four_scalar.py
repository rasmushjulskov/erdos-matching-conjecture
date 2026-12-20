"""Exact elementary bounds for the four-row step."""
from fractions import Fraction as Q
from math import comb


def parameters(k,r):
    assert k >= 3 and r >= 2
    d = Q(comb(k*(r-1),r),comb(k*r-1,r))
    return d,d*r/(r-1),d/(1-d/(r-1))


def point4(r):
    assert r >= 3
    x,y = Q(1,3),Q(1,r)
    b,B,bt,Bt = (parameters(k,j)[2] for j in (r,r-1) for k in (4,3))
    return dict(x=x,y=y,b=b,B=B,bt=bt,Bt=Bt,change=(B-b)*(1-x*y)/x)


def small_gap(t,tail=False):
    """The endpoint comparison of GAP with m=3 and operator norm 1/3."""
    d,f,B = parameters(3,t)
    E = parameters(4,t+1)[1]
    d1 = Q(4,9) if tail else d
    B1 = Q(4,9) if tail else B
    E0 = Q(27,64) if tail else E
    m = max(1,(1-E0)/(1-B1))
    v0 = 3*m*(1-B) / ((1-E)*(1 if tail else 1+Q(1,t)))
    v1 = m*B1*(3+Q(1,t))/E0
    C = max(v0*max(d1,Q(1,3)),v1*f)
    J = max(v0*max(d1*d1,Q(1,3)),v1*max(f*f,Q(1,3)))
    a,o,u = Q(7,6),Q(1,3),Q(1,25)
    gap = B-a*u*C
    residual = J-u*C*C
    return min(gap,gap**2-o**2*residual,a**2*residual-o**2*C**2)


def scalar_checks():
    A = Q(5,9)
    b0, b1 = Q(39,100), Q(27,64)
    delta = Q(21,1000)
    assert parameters(4,20)[0] > b0
    assert parameters(3,20)[2] - b1 > delta
    for r in range(3,20):
        b = parameters(4,r)[2]
        B = parameters(3,r)[2]
        assert b > b0 and B-b > delta
    c = Q(32,27)*A*A
    mean = A*delta*Q(8,3)
    z = Q(33,125)
    assert c*z/(1-b0)-mean > Q(11,100)
    assert mean-Q(1,36) > Q(3,400)/3
    assert Q(4,3)/(4*b0*b0) < Q(5,4)*Q(9,4)
    for y in (Q(0),Q(1,3)):
        gap = (1-y/3)*Q(4,3)*A*A*(1-z/(1-b1))-b1*(1-b1)
        gap += ((3-y)*A-(1-A-b0))*delta+Q(3,7)**2*y*(1-b1)*(1-z)
        assert gap > 0
    assert Q(4,7)**2*Q(4,5)+Q(1,4)+Q(9,20) < 1
    assert (2*Q(27,10)+1)*3/9 < Q(9,4)
    assert (1-parameters(4,3)[1])/(1-Q(3,7)) > Q(5,6)
    result = min(small_gap(t,t==14) for t in range(2,15))
    assert result > 0
    print('PASS four-row scalar bounds, selector margin', result)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    scalar_checks()
