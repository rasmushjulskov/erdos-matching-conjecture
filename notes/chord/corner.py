"""Rigorous two-variable expansions for x,y <= 1/24.

The log expansion is needed only at integer reciprocals. Unknown errors
are independent constant parameters on each Taylor path. At any lattice
point, some choice of these constants gives the exact input.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial
from flint import arb, arb_series, arb_mat, ctx

from segments import ball, const


ORDER = 25
EXP = 15
ERROR = Q(1, 2**90)


def tail_check():
    t = Q(1, 22)
    d = ORDER+1
    assert 2*t**d/(1-t) < ERROR
    assert 24*t**d*(d/(1-t)+t/(1-t)**2) < ERROR
    assert 24*t/(1-t)**2 < 2
    assert Q(2, 24**2) < Q(1, 200)
    assert Q(1, 200)**EXP/(1-Q(1, 200)) < ERROR


def mass_pair(x, y):
    err = arb(0, 1)*ball(ERROR)
    L = arb_series([err])
    H = arb_series([err])
    F = [const(1)]
    ypow = [const(1)]
    xpow = const(1)
    sx = sy = const(0)
    for j in range(ORDER+1):
        if j:
            ypow.append(ypow[-1]*y)
            F.append((1-sum(comb(j+1, i)*ypow[j-i]*F[i] for i in range(j)))/(j+1))
            sx, sy = (1+sx)/(1-x), (1+sy)/(1-y)
            w = ((-1)**(j+1))*F[j]*sy/j
            H += xpow*sx*w
            xpow *= x
            L += xpow*w
        L -= ypow[j]/(j+1)
    d = L.exp()
    h = x*x*H
    D = d*h.exp()
    g = const(0)
    for j in reversed(range(EXP)):
        g = g*h+const(Q(1, factorial(j+1)))
    g += arb_series([err])
    den, Den = 1-d*y/(1-y), 1-D*y/(1-y)
    return d/den, D/Den, (1-x*y)*x*H*d*g/(den*Den)


def parameters(x, y):
    b, B, change = mass_pair(x, y)
    bt, Bt, _ = mass_pair(x, y/(1-y))
    return dict(x=x, y=y, b=b, B=B, change=change, bt=bt, Bt=Bt)


def pairs(deg):
    return [(i, n-i) for n in range(deg+1) for i in range(n, -1, -1)]


@dataclass(frozen=True)
class Rectangle:
    x0: Q
    x1: Q
    y0: Q
    y1: Q

    def __post_init__(self):
        assert 0 <= self.x0 < self.x1 <= Q(1, 24)
        assert 0 <= self.y0 < self.y1 <= Q(1, 24)
        tail_check()

    def jets(self, graph, xdir, ydir, wide=False):
        def arg(a, b, d):
            m, h = ball((a+b)/2), ball((b-a)/2)
            return arb_series([m+arb(0, 1)*h if wide else m, h*d])
        x = arg(self.x0, self.x1, xdir)
        y = arg(self.y0, self.y1, ydir)
        return graph.evaluate(parameters(x, y), const)

    def inputs(self):
        x, y = const((self.x0+self.x1)/2), const((self.y0+self.y1)/2)
        return {k: float(w[0].mid()) for k, w in parameters(x, y).items()}

    def expand(self, graph, order):
        """Return coefficient rows in pairs(order-1) order and absolute errors."""
        ctx.cap = order+1
        slopes = [ball(Q(2*i+1-order, order)) for i in range(order)]
        cols = [self.jets(graph, arb(1), z) for z in slopes]
        out = []
        for j in range(order):
            # The coefficient of t^j along (1,z) is polynomial in z of degree j.
            mat = arb_mat([[z**i for i in range(j+1)] for z in slopes[:j+1]])
            series = arb_mat([[p[j] for p in col] for col in cols[:j+1]])
            result = mat.inv()*series
            out.extend(result.tolist())
        wide = self.jets(graph, arb(0, 1), arb(0, 1), True)
        if any(m.prec <= order or not m[order].is_finite() for m in wide):
            raise ArithmeticError('corner order or domain')
        if any(m.prec < order for row in cols for m in row):
            raise ArithmeticError('corner precision')
        return out, [abs(m[order]).abs_upper() for m in wide]

    def split(self, axis):
        if axis == 'x':
            mid = (self.x0+self.x1)/2
            return (Rectangle(self.x0, mid, self.y0, self.y1),
                    Rectangle(mid, self.x1, self.y0, self.y1))
        assert axis == 'y'
        mid = (self.y0+self.y1)/2
        return (Rectangle(self.x0, self.x1, self.y0, mid),
                Rectangle(self.x0, self.x1, mid, self.y1))


def test():
    from search import point
    from model import Chord
    ctx.prec = 160
    ctx.cap = 5
    for k in (25, 26, 50, 100, 1000):
        for r in (24, 25, 50, 100, 250):
            p = point(k, r)
            q = parameters(const(p['x']), const(p['y']))
            for name in p:
                assert q[name][0].contains(ball(p[name])), (k, r, name, q[name][0], ball(p[name]))
    print('25 parameter pairs enclosed')
    rect = Rectangle(Q(1, 32), Q(1, 24), Q(1, 48), Q(1, 36))
    m = Chord('middle')
    order = 7
    polys, error = rect.expand(m.graph, order)
    for k, r in [(25, 36), (33, 48), (28, 42), (31, 39)]:
        p = point(k, r)
        exact = m.graph.evaluate(p)
        dx = (2*p['x']-rect.x0-rect.x1)/(rect.x1-rect.x0)
        dy = (2*p['y']-rect.y0-rect.y1)/(rect.y1-rect.y0)
        weights = [ball(dx**i*dy**j) for i, j in pairs(order-1)]
        for idx, (val, coeffs, e) in enumerate(zip(exact, zip(*polys), error)):
            prediction = sum(z*w for z, w in zip(coeffs, weights))
            assert (prediction+arb(0, 1)*e).overlaps(ball(val)), (k, r, idx)
    print('four literal graph checks', len(polys[0]), 'scalar expressions each')


if __name__ == '__main__':
    test()
