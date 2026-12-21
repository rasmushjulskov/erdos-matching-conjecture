"""Global inequalities coming from the two ordered groups of coefficients."""

from population import (
    C,
    q,
    cp,
    sep,
    z,
    center,
    tau,
    Vm,
    Va,
    u0,
    u1,
    e,
    v,
    r,
    s0,
    site_value,
    site,
    gain,
    mass,
)


def marks(poly):
    return site_value(poly, "marks")


def tail(poly):
    return site_value(poly, "outside")


class Order:
    def sites(self):
        c, j = self.Cu, self.Ju
        floor = -tau * c
        self.ge("top mean", q)
        self.ge("separation", q - sep)
        self.ge("separation", sep - z)
        for value in (q, sep, z):
            self.ge("top range", value - center)
            self.ge("top range", cp - value)
            self.ge("top range", (value - floor) * (c - value))
        for name, op, lo, start in [("top", marks, floor, 0), ("other", tail, -j, 1)]:
            vec = [C**d for d in range(start, 4)]
            self.gram(name, vec, op)
            self.gram(name + " interval", vec[:-1], op, (C - lo) * (c - C))
            self.gram(name + " upper", vec[:-1], op, c - C)
            self.gram(name + " lower", vec[:-1], op, C - lo)
        self.gram("other all", [1, C, C**2, C**3], tail, 1 / r)
        self.gram("other interval all", [1, C, C**2], tail, (C + j) * (c - C) / r)
        self.gram("top interval refined", [1, C, C**2], marks, (C - floor) * (cp - C))
        self.ge("top variance", Vm)
        self.ge("other variance", Va)
        for high in (cp, c):
            self.ge("top quadratic", marks((C - sep) * (high - C)) / s0)
        self.ge("top variance", marks((C - floor) * (c - C)) / s0)
        # Third feature vanishes off the marks.
        self.matrix(
            "top indicator",
            [(C, False), (C**2, False), (C, True)],
            lambda f, g: (marks if f[1] or g[1] else site_value)(f[0] * g[0]),
        )

    def order(self):
        c, j = self.Cu, self.Ju
        for split in (sep, z):
            for high, lo in ((c, -tau * c), (c, 0), (cp, -tau * cp)):
                marked = marks((C - split) * ((high - lo) ** 2 - (C - lo) ** 2))
                rest = tail((split - C) * (C - lo) ** 2)
                self.ge("cubic", marked + rest)
            self.ge("separation", (split - center) * (q - split))
            for j0 in (v - self.vr[0], self.vr[1] - v):
                for j1 in (split + tau * c, c - split):
                    self.ge("separation", j0 * j1)
        for high in (z, self.upper):
            self.ge("ordered tail", tail((high - C) * C**2))
        d = C - center
        self.ge("central", tail((d + j) * d**2))
        self.ge("central", tail((z - C) * d**2))
        self.ge("central", tail((z - C) * (C + j) * d**2))
        self.gram("central", [d, d**2], tail)

    def products(self):
        c = self.Cu
        lo, hi = self.interval
        el, eh = self.er
        vl, h = self.vr
        h2, h3, h4 = [marks(C**i) for i in (2, 3, 4)]
        self.gram(
            "marked means",
            [
                1,
                v,
                q,
                h2,
                q * q,
                q * v,
                e,
                q * e,
                e * v,
                site(3),
                h3,
                site(4),
                h4,
                e * e,
                v * v,
                u0,
                u1,
            ],
        )
        self.gram("joint means", [1, e, v, q, h2, q * q, Va, z, u0, u1, mass, sep, h3, site(3)])
        gap = marks((c - C) * (C - sep)) / s0
        for p in (
            q,
            c - q,
            q - center,
            z - center,
            sep - z,
            self.sharp - z,
            Va,
            gap,
            Vm / s0,
            mass - lo,
            hi - mass,
            u0,
            u1,
            u0 - u1,
            e - el,
            eh - e,
            v - vl,
            h - v,
        ):
            self.gram("marked range", [1, q, v, z, u0, u1, e], weight=p)
        for p in (h - Va, h - v + Vm, (c - q) * (q - sep), hi - mass, mass - lo, gap):
            self.ge("marked variance", p * Va)
        for p in (c - q, q):
            self.ge("marked variance", p * Vm)
        for p in ((e - el) * (eh - e), (v - vl) * (h - v), 1 - u0, h2, Vm, gain, 1 - gain):
            self.gram("marked products", [1, e, v, q, u0, u1], weight=p)
