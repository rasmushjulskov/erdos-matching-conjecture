"""Interval arithmetic for the two-layer scalar bounds. Python 3."""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial, isqrt

if not __debug__:
    raise RuntimeError("Enable assertions")

S = 10**18


class Interval:
    """Closed intervals with a common denominator S."""

    __slots__ = ("lo", "hi")

    def __init__(self, lo, h):
        self.lo = lo
        self.hi = h
        assert type(lo) is int and type(h) is int and lo <= h

    def __repr__(self):
        return "[%.7g,%.7g]" % (self.lo / S, self.hi / S)

    def __add__(a, b):
        b = iv(b)
        return Interval(a.lo + b.lo, a.hi + b.hi)

    __radd__ = __add__

    def __neg__(a):
        return Interval(-a.hi, -a.lo)

    def __sub__(a, b):
        return a + (-iv(b))

    def __rsub__(a, b):
        return iv(b) + (-a)

    def __mul__(a, b):
        b = iv(b)
        p = a.lo * b.lo, a.hi * b.hi, a.lo * b.hi, a.hi * b.lo
        return Interval(min(p) // S, -(-max(p) // S))

    __rmul__ = __mul__

    def inv(a):
        if a.lo <= 0:
            raise ZeroDivisionError(a)
        return Interval(S * S // a.hi, -(-S * S // a.lo))

    def __truediv__(a, b):
        return a * iv(b).inv()

    def __rtruediv__(a, b):
        return iv(b) * a.inv()

    def __pow__(a, n):
        assert type(n) is int and n >= 0
        if n == 0:
            return iv(1)
        if n == 1:
            return a
        if n == 2:
            q = max(a.lo * a.lo, a.hi * a.hi)
            w = min(a.lo * a.lo, a.hi * a.hi) if a.lo * a.hi > 0 else 0
            return Interval(w // S, -(-q // S))
        return (a * a) ** (n // 2) * (a if n % 2 else 1)

    def sqrt(a):
        if a.lo < 0:
            raise ZeroDivisionError(a)
        return Interval(isqrt(a.lo * S), isqrt(a.hi * S) + 1)


def iv(a):
    if type(a) is Interval:
        return a
    if type(a) is int:
        return Interval(a * S, a * S)
    assert type(a) in (str, Q)
    b = S * Q(a)
    return Interval(int(b // 1), int(-(-b // 1)))


def mx(a, b):
    a, b = iv(a), iv(b)
    return Interval(max(a.lo, b.lo), max(a.hi, b.hi))


def mn(a, b):
    return -mx(-iv(a), -iv(b))


def span(a, b):
    return Interval(iv(a).lo, iv(b).hi)


@lru_cache(None)
def E(k, r):
    """Use 0 for infinity in either argument."""
    if k == r == 0:
        u = sum(Q(1, factorial(i)) for i in range(24))
        return span(1 / (u + Q(2, factorial(24))), 1 / u)
    if k == 0 or r == 0:
        n = k + r
        return iv(Q(n - 1, n) ** (n - 1))
    # Symmetry of E in k and r by factorial cancellation.
    k, r = max(k, r), min(k, r)
    return iv(Q(comb(k * (r - 1), r - 1), comb(k * r - 1, r - 1)))


def reciprocal(pair):
    i, j = pair
    return span(Q(1, j) if j else 0, Q(1, i))


def bump(i, d):
    return i + d if i else 0


def mass(m, r, di, dj=0):
    return span(E(bump(m[1], di), bump(r[1], dj)), E(m[0] + di, r[0] + dj))


def split(z):
    i, j = z
    assert i != j
    k = (i + j) // 2 if j and j <= 3 * i else 2 * i
    return (i, k), (k + 1, j)


def factors(m, r):
    i, j = m
    assert i == j
    y = reciprocal(r)
    F = mass(m, r, 0, -1)
    b = F * (1 - 2 * y) / (1 - y - y * F)
    return F, b


class Parameters:
    def __init__(self, m, r):
        self.m = m
        self.r = r
        self.x = x = reciprocal(m)
        self.y = y = reciprocal(r)
        self.R = R = 1 - y
        self.n = 1 + x * R
        self.d = d = 1 - x * y
        self.E = e = mass(m, r, 1)
        self.F = F = mass(m, r, 0)
        phi = mass(m, r, 1, -1)
        self.ds = (1 - 2 * y) * phi / R
        self.b = b = R * e / (1 - y * e)
        self.B = B = R * F / (1 - y * F)
        self.a = a = 1 - b
        self.A = A = 1 - B
        self.gap = delta = mx(0, B - b)
        self.f = f = 1 + iv(".13") * delta / (e * (1 - B * x * y))
        self.mh = e * (1 - B * x * y) / (1 + x)
        self.mq = self.mh * f / (b * mn(A / a, B * d / b))
        self.T = [(1 - e) / R, e * R / (R + x * y)]

    def small(self):
        m = self.m[0]
        y, R = self.y, self.R
        phi, beta = factors(self.m, self.r)
        v = [1 - beta, beta]

        def params(j):
            # All sizes in units of r.
            P = R * (m + 1)
            t = R - j * y
            a = P - 1
            q1 = (t / (a * (P - t))).sqrt()
            l1 = a * q1
            q2 = l2 = iv(0)
            if self.r[0] != 3 or j == 0:
                q2 = q1 * ((1 - y) * (t - y) / ((a - y) * (P - t - y))).sqrt()
                l2 = q2 * a * (a - y) / (1 - y)
            else:
                if self.r != (3, 3):
                    raise ZeroDivisionError
            lam = (q1 - q2) / (l1 + l2)
            o = q2 + lam * l2
            D = phi if j else phi * (1 - 2 * y) / R
            return v[j] * (1 + lam), v[j] * o, mx(1, m * D), mx(1, m * D**2)

        return beta, [params(j) for j in range(2)]

    def large(self, g, z):
        x, y, R, d, E, F = self.x, self.y, self.R, self.d, self.E, self.F
        xi = 1 + y * (1 - F) / R
        h = R - x * y
        c = (1 - F) * (1 - x / R) / (1 - E)
        j = 1 + (E - (1 - x) * F) / (1 - E)
        M = 1 / self.B - 1 + x * xi
        S = j * M
        a2 = x * R / (R - 2 * x * y)
        a3 = x * (1 - 2 * y) / (R - 3 * x * y)
        mid = a2 * (1 - a3) / 2
        rad = a2 * (1 + a3) / 2
        q0 = g * self.mq
        loss = xi * q0 / (1 - E)
        lower = (h * (xi - loss) + mid * c * (1 - q0) - rad * (c * c + S).sqrt()) / (
            1 + mid - rad
        )
        # Fourth central moment. Scale all sizes by xy.
        N = (1 + x) * R
        L = (
            (N - x * y)
            / h
            * mx(1, (1 + x) * (mx(R * (1 / self.ds - 1), 1 / E - 1) + y * E) - 1)
        )
        # (p2 - 2p3 + p4)/(p1-p2)^2
        nu = (
            3
            * R
            * (1 - x * y / h)
            * N
            * (N - x * y)
            / ((N - 2 * x * y) * (N - 3 * x * y))
            - 1
        )
        # (p1 - 7p2 + 12p3 - 6p4)/(p1-p2)=1-6(r-1)(P-r-1)/((P-2)(P-3))
        kap = mx(0, 1 - 6 * x * R * (h - x * y) / ((N - 2 * x * y) * (N - 3 * x * y)))
        if nu.lo <= 0:
            return nu
        z = iv(z)
        K = 1 + z * z * S
        p = 1 + z * j
        good = K - q0 * p * p * mx(2, 1 + nu)
        if good.lo <= 0:
            return good
        D = q0 * p + (nu * q0 * (K - q0 * p * p)).sqrt()
        T = (nu * q0 * K).sqrt() * kap * L * L * q0 / (2 * nu)
        hi = c * D / 2 + ((c * c + j / z) * (D * D / 4 + T)).sqrt()
        return lower - hi

    def smalltest(self, g):
        beta, par = self.small()
        linear = mx(*(l * C / t for (l, o, C, L), t in zip(par, self.T)))
        var = sum(o**2 * L / t for (l, o, C, L), t in zip(par, self.T))
        return beta - g * self.mq * linear - var.sqrt()


def gap(m, r):
    """Lower bound on the deficit in the first m scores."""
    assert m[0] >= 2 and r[0] >= 3
    if r[0] == 3:
        return Q(3, 50)
    if 0 < m[1] <= 5 and r[0] >= 5:
        return Q(1, 10)
    return Q(7, 100) if r[0] < 7 else Q(2, 25)


def checks(p):
    m0, m1 = p.m
    r0, _ = p.r
    x, y, R, n, d = p.x, p.y, p.R, p.n, p.d
    b, B, E, F, A, a = p.b, p.B, p.E, p.F, p.A, p.a
    xy = x * y
    rho = x / d
    r2 = R * d / (1 - 2 * xy)
    r3 = r2 * x * (1 - 2 * y) / (1 - 3 * xy)
    delta = p.gap
    # (B-b)/x bounds by comparison of two products
    zlo = b * x / (2 * (1 + x))
    zhi = R * F * x / (2 * (1 - x) * (1 - y * F) * (1 - y * E))
    if x.lo > 0:
        zlo = mx(zlo, delta / x)
        zhi = mn(zhi, delta / x)
    z = span(zlo, zhi)
    assert z.lo <= z.hi
    c = d * A * A * (1 - rho * rho * r2) / (1 - x)

    def clique(e):
        return (
            c * e
            + B * B * (1 - R * d) * a * (b + a * e)
            + (1 - b - delta * e) * d * z
            - delta * delta * e
            - a * b
        )

    for e in [iv(".59"), iv(1)]:
        yield "clique", clique(e)
    th = y / n
    h = p.mh
    vm = d / (n * (n - x * y))
    omega = (delta - B * a * y * n) / (R * E * (1 - B * x * y))
    # B >= x >= r/N follows by averaging over a partition.
    y0 = y * E

    def coeff(u, f):
        C = th + (1 - th) * (1 + omega * u) / f
        s = b + a * (y0 + u)
        jmax = (A * (1 - (1 - s) * n) + B * d * R) / n
        return C, C - jmax / (h * f)

    for edge in [0, iv(".13")]:
        C, cmin = coeff(edge, p.f)
        yield "min1", cmin + 1
        if m1 and m1 <= 2:
            yield "min3", cmin + iv(".5")
    for edge in [iv(".13"), iv(".59") - y0]:
        C, cmin = coeff(edge, 1)
        yield "cap", iv("1.1") - C
        yield "min2", cmin + iv("1.31")
    wmax = iv("1.75") - iv(".4") * x - iv(".5") * y

    def vu(e):
        s = b + a * e
        return (1 - e) * (a * b + delta * delta * e - B * B * (1 - R * d) * a * s)

    yield "upper factor", a * b + delta**2 - B**2 * (1 - R * d) * a
    yield "upper derivative", a * b * (1 - B**2 * (1 - R * d)) - delta**2
    yield "lower slope", c - delta * d * z - rho * r3 * delta**2
    yield "wmax", wmax - th - vu(y0) * vm / h**2
    if m0 >= 24 and r0 >= 24:
        yield "tail b", b - iv(".35")
        yield "tail B", iv(".39") - B
        yield "tail", b**2 * vm / (25 * (h * p.f) ** 2) - iv(".03")
    else:

        def wl(e):
            gain = (c * e + (1 - b - delta * e) * d * z) * (1 - e)
            vol = (gain - rho * r3 * vu(e)) / (1 - rho * r3)
            return vm * mx(0, vol) / (h * p.f) ** 2

        if m0 >= 3:
            yield "wmin", mn(wl(y0), wl(iv(".59"))) - iv(".03")
    g = iv(gap(p.m, p.r))
    yield "q0", mn(g * p.mq, 1 - g * p.mq)
    if m0 < 8:
        yield "small", p.smalltest(g)
    else:
        yield "large", p.large(g, Q(43, 100))


def small_variance():
    """Constants in the short small-variance proof (paper, Section 4).

    Assumptions here: x,y <= D, b < b(k,r) <= b(m,r) < B.
    The two bounds on the weights are separately checked in each box.
    """
    D, b, B, v = Q(1, 24), Q(".35"), Q(".39"), Q(".04")
    d = Q(".998")
    assert 1 - D * D > d
    assert b / (2 * (1 + D)) == Q(".168")
    assert d * (1 - B) ** 2 * (1 - D * D) > Q(".37")
    assert b * (1 - B) > (B - b) ** 2
    assert B**2 * v + D**2 / 4 < Q(".00653")
    for e, h in [(".044", ".41"), (".019", ".956")]:
        assert Q(".00653") < Q(".37") * Q(e) * Q(h)
    h, F, C = Q(".598"), Q("1.042"), Q("1.06")
    assert (1 - B) * Q(".981") > h
    assert 1 + D / d < F
    assert F * (1 + (B - b) * Q(".019") / b) < C
    assert F * (1 - b - (1 - B) * h) / b < C
    credit = (1 - B) * d * Q(".981") * Q(".168") / B - D / (4 * b)
    assert credit > Q(".22")
    assert (v + D**2 / 4) * v * ((1 - b) / b) ** 2 < Q(".083") ** 2
    K, w = Q("1.31"), Q("1.48")
    assert 3 * F**2 * v + F * C**2 < K
    assert w > 1 / (2 * b) and F * v * D < (w - 1 / (2 * b)) ** 2
    assert Q(".22") - Q(".083") > 0
    assert (Q(".22") - Q(".083")) ** 2 > w * w * K * v / 16
    margin = d * h - B - Q(4, 27) * K
    assert margin > 0
    return margin


def run(checks=checks):
    print("small variance margin %.6g" % small_variance())
    tab = Counter()
    fails = Counter()
    worst = {}

    def trybox(m, r):
        vals = []
        try:
            for k, v in checks(Parameters(m, r)):
                vals.append((k, v))
                if v.lo <= 0:
                    break
            else:
                for k, v in vals:
                    if k not in worst or v.lo < worst[k][0]:
                        worst[k] = (v.lo, m, r)
                tab["ok"] += 1
                return
            key, err = vals[-1]
        except ZeroDivisionError as e:
            key = "div"
            err = e
        if m[0] == m[1] and r[0] == r[1] or max(m[0], r[0]) > 500000:
            fails[key] += 1
            if fails[key] < 5:
                print("fail", key, err, m, r, flush=True)
            return
        tab[key] += 1

        def size(q):
            a, b = q
            return (b - a) / (a * b) if b else 1 / a

        if size(m) > size(r) or r[0] == r[1]:
            for mm in split(m):
                trybox(mm, r)
        else:
            for rr in split(r):
                trybox(m, rr)

    for m in [(i, i) for i in range(2, 8)] + [(8, 23), (24, 0)]:
        for r in [
            (3, 3),
            (4, 4),
            (5, 6),
            (7, 23),
            (24, 0),
        ]:
            trybox(m, r)
    print(tab, fails)
    for k, (v, m, r) in worst.items():
        print(k, "%.6g" % (v / S), m, r)
    return not fails


if __name__ == "__main__":
    assert run()
