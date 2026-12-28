"""Integer Taylor enclosures with a uniform remainder on the unit box."""

from fractions import Fraction as Q
from functools import lru_cache as memo
from math import comb, factorial
from flint import fmpz_poly as Poly

if not __debug__:
    raise RuntimeError("Enable assertions")

S = 1 << 92


def ceil(a, b=1):
    return -(-a // b)


def norm(p):
    return sum(abs(int(x)) for x in p.coeffs())


def mass(q):
    u = S * q
    return ceil(u.numerator, u.denominator)


class Ring:
    """Pack the coefficient of X^i Y^j at exponent i+d*j.
    Products have X degree at most 2a here, so there is no aliasing.
    """

    def __init__(self, a, b=0, stride=0):
        self.a = a
        self.b = b
        self.d = max(2 * a + 1, stride)
        self.n = (b + 1) * (a + 1)
        self.keep = [i + j * self.d for j in range(b + 1) for i in range(a + 1)]
        self.xx = TM(self, Poly([0, S]) if a else Poly(), 0)
        self.yy = TM(self, Poly([0] * self.d + [S]) if b else Poly(), 0)

    @memo(8192)
    def val(self, q):
        assert isinstance(q, (int, Q))
        v = S * q
        return TM(self, Poly([int(v // 1)]), int(v % 1 != 0))

    def __call__(self, q):
        if type(q) is TM:
            assert q.r is self
            return q
        return self.val(q)

    def trim(self, p, e):
        if not self.b:
            if p.degree() > self.a:
                e += norm(p.right_shift(self.a + 1))
                p = p.truncate(self.a + 1)
            return TM(self, p // S, ceil(e, S) + p.length())
        out = Poly()
        for u, w in enumerate(p.coeffs()):
            j, i = divmod(u, self.d)
            if j <= self.b and i <= self.a:
                out[u] = int(w) // S
            else:
                e += abs(int(w))
        return TM(self, out, ceil(e, S) + self.n)

    def inv(self, p):
        u = {}
        v = p.c.coeffs()
        d = self.d
        assert p.norm + p.e < 2 * abs(p.c0), (p, p.norm / S)
        terms = [(i % d, i // d, int(c)) for i, c in enumerate(v) if i and c]
        z = Poly()
        for h in self.keep:
            j, i = divmod(h, d)
            t = (S * S if not h else 0) - sum(
                c * u[i - x, j - y] for x, y, c in terms if x <= i and y <= j
            )
            w = u[i, j] = t // p.c0
            if w:
                z[h] = w
        # Verify the reciprocal by multiplication, including the omitted tail.
        diff = norm(p.c * z - S * S) + p.e * norm(z)
        lo = 2 * abs(p.c0) - p.norm - p.e
        return TM(self, z, ceil(diff, lo))


class TM:
    """The represented function differs from c/S by at most e/S on the box."""

    __slots__ = ("c", "e", "r", "_norm", "_inv")

    def __init__(self, r, c, e=0):
        assert e >= 0 and type(e) is int
        self.c = c
        self.e = e
        self.r = r
        self._norm = None
        self._inv = None

    @property
    def c0(self):
        return int(self.c[0])

    @property
    def norm(self):
        if self._norm is None:
            self._norm = norm(self.c)
        return self._norm

    @property
    def rad(self):
        return self.norm + self.e

    def adj(self, e):
        return TM(self.r, self.c, self.e + mass(e))

    def __add__(a, b):
        b = a.r(b)
        return TM(a.r, a.c + b.c, a.e + b.e)

    __radd__ = __add__

    def __neg__(a):
        return TM(a.r, -a.c, a.e)

    def __sub__(a, b):
        return a + (-b)

    def __rsub__(a, b):
        return (-a) + b

    def __mul__(a, b):
        if type(b) is int:
            return TM(a.r, a.c * b, a.e * abs(b))
        b = a.r(b)
        return a.r.trim(a.c * b.c, a.e * b.rad + a.norm * b.e)

    __rmul__ = __mul__

    def inv(a):
        if a._inv is None:
            a._inv = a.r.inv(a)
        return a._inv

    def __truediv__(a, b):
        return a * a.r(b).inv()

    def __rtruediv__(a, b):
        return a.inv() * b

    def __pow__(a, j):
        assert type(j) is int and j >= 0
        if not j:
            return a.r(1)
        if j == 1:
            return a
        u = a ** (j // 2)
        return u * u if j % 2 == 0 else u * u * a


def phi(t, shift=0, count=20):
    """Sum t^j/(j+shift)! with a bound on the omitted tail."""
    q = Q(t.rad, S)
    assert q < 2
    v = t.r(0)
    for i in reversed(range(count)):
        v = (v * t) + Q(1, factorial(i + shift))
    return v.adj(2 * q**count / factorial(count + shift))


def series(x, y, xh, yh, J=None):
    """Simultaneously enclose E, F and (F-E)/x even at the infinite corner."""
    R = 1 - y
    u = x / (1 - x)
    uh = xh / (1 - xh)
    assert 0 < xh < Q(1, 2) and 0 < yh < 1
    if J is None:
        J = 6
        while max(uh, yh) ** J > Q(1, 10**22):
            J += 1
    gs = [x.r(1)]
    L = D = 0
    uu = pp = ss = 1
    ip = R.inv()
    vy = [x.r(1)]
    s = 0
    for j in range(1, J + 1):
        vy.append(vy[-1] * y)
        g = (1 - sum(comb(j + 1, i) * vy[j - i] * v for i, v in enumerate(gs))) / (
            j + 1
        )
        gs.append(g)
        s = (1 + s) * ip
        z = (-1) ** (j + 1) * s * g / j
        uu *= u
        pp *= x
        if j > 1:
            ss = 1 + (1 - x) * ss
        L += vy[j] / (j * (j + 1)) + z * pp
        D += z * uu * ss
    L = L.adj(xh ** (J + 1) / (1 - xh) + yh ** (J + 1) / (1 - yh))
    D = D.adj(uh ** (J + 1) * (J + 1) / (1 - uh) ** 2)
    e = phi(x.r(-1), count=28) * phi(L)
    hj = e * D * phi(x * D, 1)
    return e, e + x * hj, hj


def fixed_m(x, y, m):
    def f(m):
        v = x.r(1)
        for i in range(m):
            v *= (m - i * y) / (1 + m - (1 + i) * y)
        return v

    e = f(m)
    a = f(m - 1)
    return e, a, (a - e) * m


def fixed_r(x, y, r):
    R = 1 - y
    e = x.r(1)
    a = x.r(0)
    for i in range(1, r):
        b = x * (i * y * y) / ((R + i * x * y) * (1 - x + i * x * y))
        a += b * (1 + x * a)
        e *= (R + i * x * y) / (1 + i * x * y)
    return e, e * (1 + x * a), e * a


def inc(pair):
    i, j = pair
    assert type(i) is type(j) is int and i > 0 and (j == 0 or j >= i)
    return Q(1, j) if j else Q(0), Q(1, i)


class Cell:
    def __init__(self, m, r):
        self.m = m
        self.r = r
        xl, xh = inc(m)
        yl, yh = inc(r)
        self.x0 = (xl + xh) / 2
        self.dx = (xh - xl) / 2
        self.y0 = (yl + yh) / 2
        self.dy = (yh - yl) / 2
        self.d = int(bool(self.dx)) + int(bool(self.dy))

    def args(self, ring, J=None):
        x = ring(self.x0) + self.dx * ring.xx
        y = ring(self.y0) + self.dy * (ring.yy if self.dx else ring.xx)
        if not self.dx and (self.dy or self.y0 <= self.x0):
            e, f, v = fixed_m(x, y, self.m[0])
        elif not self.dy:
            e, f, v = fixed_r(x, y, self.r[0])
        else:
            e, f, v = series(x, y, self.x0 + self.dx, self.y0 + self.dy, J)
        d = (1 - y) * v / ((1 - y * f) * (1 - y * e))
        return x, y, e, f, d

    def __repr__(self):
        return str((self.m, self.r))
