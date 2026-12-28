"""Positive semidefinite tests on the moments in averages.py.

Every matrix here is a Gram matrix, a nonnegative weighting or restriction
of one, or one of the spectral or Cauchy–Schwarz bounds in FIXED.md.
"""

from functools import cache, lru_cache
from math import prod

from algebra import Q, Param, Sum, System, gram, join, sample, split, unknown
from averages import Averages


def squares(basis, weight=1):
    return gram(basis, lambda a, b: a * b * weight)


def restrict(mat, ids, weight):
    return gram(ids, lambda i, j: mat[i][j] * weight)


def extend(mat, ids, factors):
    pairs = [(i, u) for u in factors for i in ids]
    return gram(pairs, lambda a, b: a[1] * b[1] * mat[a[0]][b[0]])


class Tests(Averages):
    def measures(self, ms, sigma):
        # Column = word on X, power of the deleted score, scalar.
        def columns(*words):
            return [(w, 0, Sum(1)) for w in words]

        rows = columns((), (1,), (2,), (1, 1), (3,), (1, 2), (1, 1, 1))
        points = [((), 1, Sum(1)), ((1,), 1, Sum(1)), ((), 2, Sum(1))]
        base = rows + points + columns((1, 1, 1, 1), (2, 2), (1, 3), (1, 1, 2), (4,))
        base += [
            ((1, 1), 1, Sum(1)),
            ((2,), 1, Sum(1)),
            ((1,), 2, Sum(1)),
            ((), 3, Sum(1)),
        ]
        base += [
            ((), 0, z)
            for z in [
                self.W(2),
                self.u,
                self.H((1,)),
                self.H((2,)),
                self.P((1, 1)),
                self.H((1, 1)),
                self.W(3),
            ]
        ]

        def entry(i, j):
            w, power, p = i
            v, b, q = j
            # One positive point power means a column scaled by sqrt(r).
            # Scale the between-group entries by an extra sigma * sqrt(r).
            factor = sigma if (power == 0) != (b == 0) else 1
            return p * q * self.edge(key, join(w, v), (), power + b) * factor

        zp, zg = unknown("zp"), unknown("zg")
        total = (self.a2 - self.a3) * self.S("R") + self.a2 * self.a3 * (
            self.variance - self.v1
        )
        for key, label, bound in [
            ("P", "P", zp),
            ("D", "Delta", zg),
            ("h", "F", total - zp - zg),
        ]:
            mat = gram(base, entry)
            v = [
                z * self.S(key, w, (), power) * (sigma if power else 1)
                for w, power, z in base
            ]
            ms[label] = [a + [b] for a, b in zip(mat, v)] + [v + [bound]]
        # Only the following small submatrices of the pivot tests are used.
        piv = rows[:2] + points[:1]

        def pivot(a, b):
            return self.pivot(join(a[0], b[0]), a[1] + b[1], True)

        ms["PU"] = gram(piv, pivot)

    def spectrum(self, ms, three):
        cols = [
            ("R", ()),
            ("H", ()),
            ("H", (1,)),
            ("H", (2,)),
            ("H", (1, 1)),
            ("R", (1,)),
            ("R", (2,)),
            ("R", (3,)),
        ]
        if three:
            cols.extend([("P", (1,)), ("P", (1, 1)), ("P", (2,))])

        def tail(a, b):
            return self.inner(a, b) - self.mean(a) * self.mean(b) - self.G(a, b)

        ms["bp"] = gram(cols, lambda a, b: self.a2 * tail(a, b) - self.BB(a, b))
        ms["bn"] = gram(cols, lambda a, b: self.a3 * tail(a, b) + self.BB(a, b))

        def projection(a, b):
            if isinstance(a[0], str):
                if isinstance(b[0], str):
                    return self.G(a, b)
                k, w, v = self.args(a)
                return self.edge(k, join(w, b), v) - self.M(b) * self.mean(a)
            if isinstance(b[0], str):
                return projection(b, a)
            return self.M(join(a, b)) - self.M(a) * self.M(b)

        ms["bg"] = gram(cols[1:] + [(1,), (2,), (3,)], projection)

    def offrow(self, ms):
        # Average (1) with weights H and G, then take the inner product
        # of the two decreasing, centred vectors of linear coefficients.
        h = ("H", ())
        t = ("R", ())
        hh = self.G(h, h)
        hb = self.BB(h, h)
        y = self.U("h") - self.d * (
            (1 - self.s) * (self.s - self.B) + self.rho * hh - self.rho**2 * hb
        )
        cov = self.G(t, h) - self.B * hh
        g = (
            self.A * (1 - self.p) * (self.s - self.F)
            + self.rho * cov
            - self.rho**2 * (self.BB(t, h) - self.B * hb)
        )
        ms["ypos"] = [[y]]
        ms["gpos"] = [[g]]
        ms["cov"] = [[cov]]

    def local(self, ms, case, g):
        one = Sum(1)
        w, e, s, t = self.W(2), self.u, self.W(3), self.W(4)
        h, m, p, r = self.H((1,)), self.H((2,)), self.P((1, 1)), self.H((1, 1))
        M = [one, w, e, h, s, m, p, r]
        ms["Mom"] = squares(M + [w * w, w * e, e * e, h * e, h * w, t, w * s, s * e])
        for k in ("P", "Delta", "F"):
            ms["e" + k] = extend(ms[k], [0, 1, 2, 3, -1], [one, w, e])
        for k, key in (("4", "D"), ("5", "h")):
            basis = [
                ((), one),
                ((1,), one),
                ((2,), one),
                ((1, 1), one),
                ((), w),
                ((), e),
            ]
            ms["esupport" + k] = gram(
                basis, lambda a, b: a[1] * b[1] * self.U(key, join(a[0], b[0]))
            )

        c = self.d * self.A**2 * (1 - self.rho**2 * self.a2) / (1 - self.x)
        lower = (
            (1 - self.rho * self.a3) * self.v1
            + self.rho * self.a3 * self.variance
            - c * self.e * (1 - self.e)
            - (1 - self.mu) * self.tau
        )
        for key, diff in [
            ("vol", lower),
            ("y", ms["ypos"][0][0]),
            ("g", ms["gpos"][0][0]),
            ("var", self.variance - self.v1),
        ]:
            ms["q" + key] = squares(M[:5], diff)
        bounds = [
            ("w", w - self.w_low),
            ("W", self.w_high - w),
            ("d", e - self.low),
            ("D", self.high - e),
        ]
        order = gram([1, 2, 3], lambda i, j: self.W(i + j))
        pivot = gram(
            [((), 0), ((1,), 0), ((), 1)],
            lambda a, b: self.pivot(join(a[0], b[0]), a[1] + b[1]),
        )
        for letter, z in bounds:
            ms[letter + "Mom"] = squares(M, z)
            for k in ["P", "Delta", "F"]:
                ms[letter + "_" + k] = restrict(ms[k], [0, 1, 2, 3, -1, -2, -3], z)
            ms[letter + "_W"] = restrict(order, range(3), z)
            ms[letter + "_PU"] = restrict(ms["PU"], [0], z)
            ms[letter + "_bp"] = restrict(ms["bp"], [0, 1], z)
            ms[letter + "_Pivot"] = restrict(pivot, range(3), z)

        base = [one, w, s, t, e, p, r, h, m]
        short = [one, w, s, e]
        ms["sx0"] = squares(base + [w * w, w * s, w * e, e * e])
        weights = [
            (w - self.w_low) * (self.w_high - w),
            (e - self.low) * (self.high - e),
            self.cap**2 * w - t,
            t,
        ]
        for j, z in enumerate(weights, 1):
            ms["sx" + str(j)] = squares(short, z)
        cols = [(i, u) for i in [1, 2, 3, 4] for u in short]
        ms["wmp"] = gram(cols, lambda a, b: a[1] * b[1] * self.W(a[0] + b[0]))

        def capped(i):
            return (
                (self.max + self.min) * self.W(i + 1)
                - self.W(i + 2)
                - self.max * self.min * self.W(i)
            )

        ms["wma"] = gram(cols[:12], lambda a, b: a[1] * b[1] * capped(a[0] + b[0]))

        V = 2 * w - t
        D = 2 * s - self.W(5)
        cuts = {
            "A": [1 - g - D, 1 - V],
            "4": [(1 - g) * V - D, V - 1],
            "F": [],
        }
        for j, z in enumerate(cuts[case]):
            ms["cutM" + str(j)] = squares(base[:5], z)
        ms["variance"] = [[self.variance - self.v1]]

    def swaps(self, ms):
        one = Sum(1)
        base = [
            (w, j, one)
            for w, j in [
                ((), 0),
                ((1,), 0),
                ((), 1),
                ((1, 1), 0),
                ((2,), 0),
                ((1,), 1),
                ((), 2),
                ((1, 1, 1), 0),
                ((1, 2), 0),
                ((3,), 0),
                ((2,), 1),
                ((1, 1), 1),
                ((1,), 2),
                ((), 3),
            ]
        ]
        base.extend(((), 0, z) for z in [self.W(2), self.W(3), self.H((1,)), self.u])
        for k in ["P", "H"]:
            ms["J" + k] = gram(
                base,
                lambda a, b: a[2] * b[2] * self.swap(k, join(a[0], b[0]), a[1] + b[1]),
            )

    def three_rows(self, ms):
        # Ordered partition X,Z,Y. Use lower failures H and upper failures P.
        @cache
        def pair(i, a, j, b):
            if i == "P" and not a:
                return (pair("R", (), j, b) - self.B * pair("H", (), j, b)) / self.A
            if j == "P" and not b:
                return (pair(i, a, "R", ()) - self.B * pair(i, a, "H", ())) / self.A
            return self.disjoint((i, a), (j, b))

        p = self.p
        L = self.L("P")
        S = self.S("P")
        L2 = self.L("P", (1,)) - self.mean1 * L
        LS = self.S("P", (1,)) - self.mean1 * S
        a = self.A + self.rho * self.tau
        b = -self.rho * self.lam
        d = -(self.rho**2)
        value = (
            a**2 * p
            + b**2 * L2
            + d**2 * unknown("zp")
            + 2 * (a * b * L + a * d * S + b * d * LS)
        )
        ph = pair("P", (), "H", ())
        delta = (ph - pair("P", (), "P", ())) / 2
        ms["opp"] = [[p, delta], [delta, value - (1 - p - self.s + ph)]]

        @cache
        def single(k, w, v):
            # One marked function and the word v on a disjoint upper row.
            f = {"1": self.M, "P": self.P, "H": self.H}[k]
            z = Sum()
            for j, h, u in sample(v):
                prob = (
                    self.prob(j, True)
                    if k != "H"
                    else prod(
                        (Q(1) - i * self.y) / (1 - i * self.x * self.y)
                        for i in range(j)
                    )
                )
                for a, b in split(h):
                    z += (
                        u
                        * prob
                        * (-1) ** len(a)
                        * self.x ** (j - len(b))
                        * prod(self.W(i) for i in b)
                        * f(join(w, a))
                    )
            return z

        @cache
        def complement(w, v, both):
            # Eliminate every factor on Z in favour of X and Y.
            z = Sum()
            for a, b in split(v):
                factor = (-1) ** len(a) * prod(2 * self.W(i) for i in b)
                for i, j in split(a):
                    x = join(w, i)
                    t = pair("P", x, "H", j) if both else single("H", j, x)
                    z += factor * t
            return z

        @cache
        def patterns(w, v):
            a = single("P", w, v)
            b = single("P", v, w)
            c = complement(w, v, False)
            ab = pair("P", w, "P", v)
            ac = complement(w, v, True)
            bc = complement(v, w, True)
            t = single("1", w, v)
            abc = t - a - b - c + ab + ac + bc
            # 011, 110, 111, 001, 010 in failure bits. Two more follow by symmetry.
            return bc - abc, ab - abc, abc, t - a - b + ab, t - a - c + ac

        basis = [((), ()), ((1,), ()), ((), (1,))]
        for i in range(5):
            ms["tri" + str(i)] = gram(
                basis, lambda a, b: patterns(join(a[0], b[0]), join(a[1], b[1]))[i]
            )


@lru_cache(4)
def system(case, three, g, sigma):
    """The same matrix list applies throughout a range of m,r."""
    assert case in ("A", "4", "F") and isinstance(g, Q)
    args = tuple(Param.make("input", j) for j in range(5))
    k = Tests(args, case == "F", three)
    ms = {}
    k.measures(ms, sigma if isinstance(sigma, Q) else k.y * sigma)
    k.spectrum(ms, three)
    if three:
        k.three_rows(ms)
    k.offrow(ms)
    k.local(ms, case, g)
    k.swaps(ms)
    out = System(ms)
    out.cap = k.cap
    out.u_max = k.high
    k.clear()
    return out
