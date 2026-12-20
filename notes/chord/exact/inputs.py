"""Integer polynomial enclosures of the parameters at reciprocal integers."""
from fractions import Fraction as Q
from math import comb

from dyadic import Ring


def at_point(k, r):
    # Two equal binomial expressions. Use the shorter product.
    def weight(s, d):
        n = s*d - 1
        j, a = sorted((s-1, d))
        D = Q(comb(n-a, j), comb(n, j))
        return D/(1-D/(d-1))
    b, B = weight(k, r), weight(k-1, r)
    return dict(x=Q(1,k-1), y=Q(1,r), b=b, B=B, change=(B-b)*Q(k*r-1-r,r),
                bt=weight(k,r-1), Bt=weight(k-1,r-1))


def vary_rank(y, k):
    d = y.ring(1)
    for i in range(1, k):
        d *= 1 - 1/(k - i*y)
    return d/(1 - d*y/(1-y))


def vary_rows(x, r):
    # Write D(m,r)/D(k,r) as the product of 1+x^2 c_i.
    d, q = x.ring(1), x.ring(0)
    for i in range(r):
        h = r+i*x
        d *= 1-1/h
        c = i / ((h-1)*(h-r*x))
        q += (1 + x*x*q)*c
    D = d*(1+x*x*q)
    lo, hi = 1-d/(r-1), 1-D/(r-1)
    return d/lo, D/hi, (1-x/r)*x*d*q/(lo*hi)


def on_line(R, axis, other, centre, radius):
    w = R.variable(0, centre, radius)
    if axis == "x":
        x, y = w, R(Q(1,other))
        b, B, change = vary_rows(x, other)
        bt, Bt, _ = vary_rows(x, other-1)
    else:
        assert axis == "y"
        x, y = R(Q(1,other-1)), w
        b, B = vary_rank(y, other), vary_rank(y, other-1)
        bt, Bt = vary_rank(y/(1-y), other), vary_rank(y/(1-y), other-1)
        change = (B-b)*(other-1-y)
    return dict(x=x, y=y, b=b, B=B, bt=bt, Bt=Bt, change=change)


def corner_pair(x, y):
    """Finite series, with the errors charged immediately at their point of use."""
    R = x.ring
    depth, terms = 36, 24
    t = Q(1, 22)
    d = depth+1
    log_tail = 2*t**d/(1-t)
    quotient_tail = 24*t**d*(d/(1-t)+t/(1-t)**2)
    assert 24*t/(1-t)**2 < 2 and Q(2, 24**2) < Q(1, 200)
    rel_tail = Q(1, 200)**terms / (1-Q(1,200))

    # Power means by telescoping. Build the two log polynomials
    # backwards in x to avoid losing small powers.
    f = [R(1)]
    yp = [R(1)]
    sx = sy = R(0)
    recip_x, recip_y = 1/(1-x), 1/(1-y)
    terms1, terms2 = [], []
    base = R(-1)
    for j in range(1, d):
        yp.append(yp[-1]*y)
        base -= yp[-1]/(j+1)
        nxt = 1 - sum(comb(j+1,i)*yp[j-i]*f[i] for i in range(j))
        f.append(nxt/(j+1))
        sx = recip_x*(1+sx)
        sy = recip_y*(1+sy)
        term = f[j]*sy/j
        if j % 2 == 0:
            term = -term
        terms1.append(term)
        terms2.append(term*sx)

    def horner(t, values):
        h = R(0)
        for a in reversed(values):
            h = h*t + a
        return h

    L = (base + x*horner(x, terms1)).widen(log_tail)
    H = horner(x, terms2).widen(quotient_tail)
    d0 = L.exp()
    z = x*x*H
    # (exp(z)-1)/z, with |z| <= 1/200 at reciprocal lattice points.
    g = R(1)
    for j in range(terms, 1, -1):
        g = 1 + g*z/j
    g = g.widen(rel_tail)
    d1 = d0*(1+z*g)
    a0, a1 = 1-d0*y*recip_y, 1-d1*y*recip_y
    return d0/a0, d1/a1, x*(1-x*y)*H*d0*g/(a0*a1)


def on_rectangle(R, x0, x1, y0, y1):
    assert 0 <= x0 < x1 <= Q(1,24)
    assert 0 <= y0 < y1 <= Q(1,24)
    x = R.variable(0, (x0+x1)/2, (x1-x0)/2)
    y = R.variable(1, (y0+y1)/2, (y1-y0)/2)
    b, B, change = corner_pair(x,y)
    bt, Bt, _ = corner_pair(x,y/(1-y))
    return dict(x=x, y=y, b=b, B=B, change=change, bt=bt, Bt=Bt)
