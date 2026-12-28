"""Evaluation rules for the two-layer square tests.

P and H in variable names stand for the UPPER AND LOWER FAILURES.
R stands for the failure mixture AP+BH, 1 for the constant function,
D for H-P, and g and h for the two success weights. All tuples of
positive integers are words in the power sums M_j on one row.
"""

from functools import cache
from math import comb, prod

from algebra import Q, Sum, join, name, sample, split, unknown


class Averages:
    def __init__(self, point, far, three):
        x, y, E, F, change = point
        self.x = x
        self.y = y
        self.F = F
        self.n = n = 1 + x - x * y
        self.R = R = 1 - y
        self.d = d = 1 - x * y
        self.theta = y / n
        self.mean1 = 1 / n
        self.rho = x / d
        self.B = B = R * F / (1 - y * F)
        self.A = A = 1 - B
        b = R * E / (1 - y * E)
        self.u = unknown("de")
        self.e = e = self.u + y * E
        self.p = b * (1 - e)
        self.s = b + (1 - b) * e
        self.mu = b + (x * change) * e
        self.tau = (d * change) * (1 - e)
        f = 1 if far else 1 + Q(13, 100) * x * change / (E * (1 - B * x * y))
        self.mass = E * (A + B * d) / (1 + x) * f
        self.vm = d / (n * (n - x * y))
        self.lam = self.mass / self.vm
        self.v1 = self.lam**2 * self.vm * (self.W(2) - self.theta)
        self.a2 = R * d / (1 - 2 * x * y)
        self.a3 = self.a2 * x * (1 - 2 * y) / (1 - 3 * x * y)
        self.variance = (
            self.p * (1 - B**2)
            + B**2 * (self.s**2 + R * d * self.s * (1 - self.s))
            - self.mu**2
        )
        self.w_low = self.theta + (0 if three else Q(3, 100))
        self.w_high = Q(7, 4) - Q(2, 5) * x - y * Q(1, 2)
        self.low, self.high = (Q(13, 100), Q(59, 100)) if far else (0, Q(13, 100))
        self.min, self.max = (
            (-Q(131, 100), Q(11, 10)) if far else (-Q(1, 2) if three else -1, 1)
        )
        self.cap = Q(131, 100) if far else 1

    def W(self, i):
        assert i >= 1
        return Sum(1) if i == 1 else unknown("w" + str(i))

    @cache
    def prob(self, j, off=False):
        """Probability of j specified labels times m^j, off an upper row if requested."""
        return prod(
            (1 - i * self.y) / (self.n - (self.x if off else 0) - i * self.x * self.y)
            for i in range(j)
        )

    @cache
    def M(self, w):
        return sum(
            (
                self.prob(j) * self.x ** (j - len(h)) * u * prod(self.W(i) for i in h)
                for j, h, u in sample(w)
            ),
            Sum(),
        )

    def H(self, w):
        return unknown("H" + name(w)) if w else self.s

    def P(self, w):
        if not w:
            return self.p
        if len(w) > 1:
            return unknown("P" + name(w))
        i = w[0]
        u = self.mu * self.W(i) * self.mean1 - self.mass * (
            self.W(i + 1) - self.theta * self.W(i)
        )
        return (
            u - self.B * (self.d * self.H(w) + self.y * self.W(i) * self.s)
        ) / self.A

    def combine(self, k, f):
        if k == "R":
            return self.A * f("P") + self.B * f("H")
        if k == "D":
            return f("H") - f("P")
        if k == "h":
            return f("1") - f("H")
        if k == "g":
            return f("1") - f("P")
        raise KeyError(k)

    @cache
    def edge(self, k, w=(), v=(), j=0, field=False):
        """Average on X = Y+i. Use a factor r exactly when j>0.
        'field' adds one factor of the residual S(X).
        """
        if k not in ("P", "H", "1"):
            return self.combine(k, lambda key: self.edge(key, w, v, j, field))
        z = Sum()
        if k == "H":
            # Expand M(X) in terms of M(Y) and c_i.
            for a, b in split(w):
                power = j + sum(a)
                word = join(b, v)
                if field:
                    t = self.insert(word, power)
                else:
                    t = self.H(word)
                    if power:
                        t = self.W(power) * t - self.x * self.H(join(word, (power,)))
                z += (self.y if power and not j else 1) * t
        else:
            # Expand M(Y) in terms of M(X) and c_i.
            for a, b in split(v):
                power = j + sum(a)
                word = join(w, b, (power,))
                if field:
                    t = unknown("rP" + name(word)) if k == "P" else self.residual(word)
                else:
                    t = self.P(word) if k == "P" else self.M(word)
                z += (-1) ** len(a) * (self.y if power and not j else 1) * t
        return z

    def L(self, k, w=(), v=(), j=0):
        return self.edge(k, join(w, (1,)), v, j) - self.mean1 * self.edge(k, w, v, j)

    def S(self, k, w=(), v=(), j=0):
        return self.edge(k, w, v, j, True)

    def U(self, k, w=(), v=(), j=0):
        return (
            self.lam * self.L(k, w, v, j)
            + self.rho * self.S(k, w, v, j)
            - self.tau * self.edge(k, w, v, j)
        )

    @cache
    def residual(self, w):
        """E M_w S by conditioning on the disjoint row. Drop constants and linears."""
        z = Sum()
        for j, h, u in sample(w):
            for a, b in split(h):
                if len(a) < 2:
                    continue
                center = (
                    self.edge("R", a) - self.mu * self.M(a) + self.lam * self.L("1", a)
                )
                f = self.prob(j, True) * u * self.d**2
                z += (
                    f
                    * (-1) ** len(a)
                    * self.x ** (j - len(b) - 2)
                    * prod(self.W(i) for i in b)
                    * center
                )
        return z

    @cache
    def insert(self, w, j):
        """Lower moment with S, using the disjoint identity (7)."""
        if not j:
            return unknown("rH" + name(w))
        if j + sum(w) > 3:
            return unknown("rH" + name(w) + "i" + str(j))
        h = self.H
        v = join(w, (j,))
        f = self.W(j)
        x, y, n, d, R = self.x, self.y, self.n, self.d, self.R
        e0 = -((2 - y) * d + x * R) / (n * (n - x * y))
        g = ("H", w)
        t = ("R", (j,))
        z = (
            f * self.insert(w, 0)
            - x * self.insert(v, 0)
            + d * self.G(g, t)
            - x * self.BB(g, t)
        )
        z += self.mu * d * d * ((R / n) * f * h(w) - h(v))
        z += (
            self.lam
            * d
            * (
                R * (f * h(join(w, (1,))) - x * h(join(v, (1,))))
                - (y - x / n) * h(v)
                + (1 - x) * h(join(w, (j + 1,)))
                + (1 + e0) * h(w) * self.W(j + 1)
                + (y * (R - e0) - 1) / n * f * h(w)
            )
        )
        return z / (1 - x)

    @staticmethod
    def args(col):
        k, w = col
        return (k, (), w) if k == "H" else (k, w, ())

    def mean(self, col):
        return self.edge(*self.args(col))

    def inner(self, c, h):
        """Before averaging out the deletion and the random lower threshold."""
        i, s, u = self.args(c)
        j, t, v = self.args(h)
        a, b = join(s, t), join(u, v)
        if "P" in (i, j):
            return self.edge("P", a, b)
        if i == j == "R":
            return self.edge("P", a, b) + self.B**2 * self.edge("D", a, b)
        return self.edge("R" if "R" in (i, j) else "H", a, b)

    @staticmethod
    def symbol(key, c, h):
        return unknown(key + "_".join(sorted(i + name(w) for i, w in (c, h))))

    def G(self, c, h):
        if ("R", ()) in (c, h):
            other = h if c == ("R", ()) else c
            return -self.lam * self.L(*self.args(other))
        return self.symbol("G", c, h)

    def BB(self, c, h):
        if ("R", ()) in (c, h):
            other = h if c == ("R", ()) else c
            return self.S(*self.args(other))
        return self.symbol("B", c, h)

    def disjoint(self, c, h):
        return (
            self.mean(c) * self.mean(h)
            - self.rho * self.G(c, h)
            + self.rho**2 * self.BB(c, h)
        )

    @cache
    def pivot(self, w, j, field=False):
        """The ordered two-deletion weight, optionally multiplied by U."""
        z = Sum()
        f = self.U if field else self.edge
        for power in range(j + 1):
            u = f("H", w, () if not power else (power,), 1 + j - power)
            v = f("H", w, (1 + power,), j - power)
            z += comb(j, power) * (
                (self.y if power else self.R) * u - (self.y if j > power else 1) * v
            )
        return z

    @cache
    def swap(self, k, w, j):
        """Swap weight with word w on the intersection and (c_i+c_j)^j."""
        x, y, n = self.x, self.y, self.n
        a = 1 if k == "P" else self.R
        f = self.P if k == "P" else self.H

        def term(i, power, w):
            u = join(w, (i,))
            if power:
                return (
                    (y if i else a)
                    / n
                    * (self.W(power) * f(u) - x * f(join(u, (power,))))
                )
            assert i > 0
            return (1 - x * a / n) * f(u)

        z = Sum()
        for u, v in split(w):
            for power in range(j + 1):
                i = sum(u) + power
                h = j - power
                z += (
                    (-1) ** len(u)
                    * comb(j, power)
                    * (term(i, h + 1, v) - term(i + 1, h, v))
                )
        return z

    @classmethod
    def clear(cls):
        for func in vars(Averages).values():
            if hasattr(func, "cache_clear"):
                func.cache_clear()
