"""One-parameter Taylor enclosures for the finite-slice system."""
from dataclasses import dataclass
from fractions import Fraction as Q
from math import prod
from flint import arb, arb_poly, arb_series, ctx


def ball(q):
    return arb(q.numerator)/q.denominator


def const(v):
    return arb_series([ball(v)])


def at_x(x, r):
    # Number of rows varies. Calculate the divided difference without 1/x.
    y = const(Q(1, r))
    d, D, dif = const(1), const(1), const(0)
    for i in range(r):
        old = d
        u, v = 1+x*y*i, 1-x+x*y*i
        f, g = 1-y/u, 1-y*(1-x)/v
        d, D = d*f, D*g
        dif = dif*g+old*y*y*i/(u*v)
    den, Den = 1-d/(r-1), 1-D/(r-1)
    return d/den, D/Den, (1-x*y)*x*dif/(den*Den)


def at_y(y, k):
    d = prod(1-1/(k-i*y) for i in range(1, k))
    return d/(1-d*y/(1-y))


@dataclass(frozen=True)
class Segment:
    variable: str
    other: int
    center: Q
    radius: Q

    def params(self, wide=False):
        assert self.center >= self.radius >= 0
        m, r = ball(self.center), ball(self.radius)
        t = arb_series([m+arb(0, 1)*r if wide else m, r])
        if self.variable == 'x':
            assert self.center+self.radius <= Q(1, 4) and self.other >= 3
            x, y = t, const(Q(1, self.other))
            b, B, change = at_x(x, self.other)
            bt, Bt, _ = at_x(x, self.other-1)
        elif self.variable == 'y':
            assert self.center+self.radius <= Q(1, 3) and self.other >= 3
            k = self.other
            x, y = const(Q(1, k-1)), t
            b, B = at_y(y, k), at_y(y, k-1)
            change = (B-b)*(1-x*y)/x
            bt, Bt = at_y(y/(1-y), k), at_y(y/(1-y), k-1)
        else:
            raise ValueError(self.variable)
        return dict(x=x, y=y, b=b, B=B, change=change, bt=bt, Bt=Bt)

    def inputs(self):
        return {k: float(w[0].mid()) for k, w in self.params().items()}

    def expand(self, graph, order, enclosed=True):
        """Each last coefficient covers all Lagrange remainders on [-1,1]."""
        ctx.cap = order+1
        exact = graph.evaluate(self.params(), const)
        if enclosed:
            wide = graph.evaluate(self.params(True), const)
        else:
            wide = exact
        result = []
        for f, g in zip(exact, wide):
            if min(f.prec, g.prec) <= order or not g[order].is_finite():
                raise ArithmeticError('Taylor expansion out of range')
            result.append(arb_poly([f[j] for j in range(order)]+[g[order]]))
        return result
