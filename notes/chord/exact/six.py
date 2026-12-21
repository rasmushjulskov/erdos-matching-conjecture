"""Check the same six-coordinate bound for d = 1, 2 as for d >= 3.

All polynomials have integer coefficients in r-3. Each divisor has positive
constant term and nonnegative coefficients. No numerical evaluation is used.
"""
from math import prod

from three_low import constants
from three_matrix import matrix
from univariate import RF, common, determinant, fraction, negative, positive, weights


class Quadratic:
    """a + b*s with s^2 = delta. Only division by positive scalars occurs."""
    def __init__(self, a, b=0):
        self.a, self.b = fraction(a), fraction(b)

    def __neg__(self):
        return Quadratic(-self.a, -self.b)

    def __add__(self, other):
        q = embed(other)
        return Quadratic(self.a+q.a, self.b+q.b)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        q = embed(other)
        return Quadratic(self.a*q.a+self.b*q.b*self.delta, self.a*q.b+self.b*q.a)

    __rmul__ = __mul__

    def __truediv__(self, other):
        q = embed(other)
        assert not q.b.p
        positive(q.a.p)
        inv = RF(RF(1).extend(q.a.integer, q.a.factors), 1, (q.a.p,))
        return Quadratic(self.a*inv, self.b*inv)

    def __rtruediv__(self, other):
        return embed(other)/self


def embed(x):
    return x if isinstance(x, Quadratic) else Quadratic(x)


def star(r, d):
    n = 3*r-1
    def coefficient(a, b=None):
        if b is None:
            mu = 1-(n-a)*(n-a-1)/n/(n-1)
            g = (n-1)*(1-mu)/(n-2)
            return g if d == 1 else 1-mu-2*g
        mu = 2*a*b/n/(n-1)
        g = (b-(n-1)*mu)/(n-2)
        return g if d == 1 else -mu-2*g
    t = r-1
    return [coefficient(*ab) for ab in [(r,), (t,), (r,r), (r,t), (t,r), (t,t)]]


def check(w, d):
    r = RF((3,1))
    u = (-1)**d * prod((r-i)/(2*r-1-i) for i in range(d))
    x, y = 1/r, d/r
    Quadratic.delta = (1-y)*(2-y)/2
    s = Quadratic(0,1)
    args = [x, y, RF(1)/d, u, s]
    m = matrix({k:embed(v) for k,v in w.items()}, *map(embed,args))

    # Congruence by diag(1,s,1,1,s,s) eliminates every square root.
    scale = [1,s,1,1,s,s]
    m = [[a*scale[i]*scale[j] for j,a in enumerate(row)] for i,row in enumerate(m)]
    assert len(m) == 6 and all(len(row) == 6 for row in m)
    assert all(not a.b.p for row in m for a in row)
    n0, f = common([a.a for row in m for a in row])
    h = [[a.a.extend(n0,f) for a in row] for row in m]
    assert h == list(map(list,zip(*h)))
    v = star(r,d)
    positive(v[0].p if d==1 else negative(v[0].p))
    for row in h:
        assert not sum(RF(a)*b for a,b in zip(row,v)).p
    degrees = []
    for i in range(1,6):
        p = determinant([row[1:i+1] for row in h[1:i+1]])
        positive(p)
        degrees.append(len(p)-1)
    print("PASS six coordinates at degree",d,"star kernel, positive minors of degrees",*degrees)


def run():
    w = weights()
    constants(w)
    for d in (1,2):
        check(w,d)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    run()
