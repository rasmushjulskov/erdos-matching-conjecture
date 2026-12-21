"""Lists of Grams and scalar tests in manuscript order within each tag."""

from collections import defaultdict
from fractions import Fraction as Q

from formal import pol, basis
from population import (
    C,
    G,
    H,
    J,
    T,
    U,
    X,
    Y,
    Z,
    e,
    v,
    r,
    b,
    B,
    m,
    N,
    A,
    a,
    u0,
    u1,
    q,
    h,
    rho,
    fac,
    Fm,
    c0,
    j0,
    e_star,
    v_star,
    site,
    product,
    site_value,
)
from expect import integration as avg


FEATURES = [
    ("p", (1,)),
    ("p", (2,)),
    ("p", (3,)),
    ("t", ()),
    ("h", ()),
    ("h", (1,)),
    ("h", (1, 1)),
    ("t", (1,)),
    ("t", (2,)),
    ("t", (3,)),
    ("h", (2,)),
    ("t", (1, 1)),
]
JOINT = [dict(p=1, t=T, h=H)[key] * product(p, Y if key == "h" else X) for key, p in FEATURES]
WEIGHT = dict(w=H, v=G - H, d=1 - G, h=H, q=1 - H)
RESIDUAL = U - ((A - h) / rho + J) / (m * b)


class Book:
    def __init__(self, region, area):
        self.items = defaultdict(list)
        self.area = area
        self.region = region
        lo, hi = {
            "low": (0, Q(1, 10)),
            "high": (0, Q(1, 10)),
            "middle": (Q(1, 10), Q(3, 10)),
            "far": (Q(3, 10), None),
        }.get(region, (0, Q(1, 10)))
        self.er = el, eh = (e_star + lo, Q(61, 100) if hi is None else e_star + hi)
        self.vr = {
            "low": (Q(1, 16 if area == "corner" else 1000), Q(17, 20) * v_star),
            "high": (Q(11, 10) * v_star, Q(9, 4)),
            "middle": (Q(1, 1000), Q(9, 4)),
            "far": (Q(1, 1000), Q(9, 4)),
        }.get(region, (Q(17, 20) * v_star, Q(11, 10) * v_star))
        self.interval = {
            "small": (Q(3, 100), Q(7, 50)),
            "medium": (Q(7, 50), Q(13, 50)),
            "large": (Q(13, 50), Q(1)),
        }.get(region)
        hlo, hhi = a * (1 - eh), a * (1 - el)
        mulo = A * (hlo + eh) + B * hlo
        self.Cu = fac * (1 - mulo - B * (1 - hhi) * N / (r * (N - r + 1))) / b
        self.Ju = fac * (mulo - (A + B / r) * hlo * N / (N - r + 1)) / b
        self.Vmax = (a * b + (B - b) ** 2) * (1 - el) / b**2

    def put(self, tag, dimension, entries):
        entries = [pol(z) for z in entries]
        assert len(entries) == max(1, dimension * (dimension + 1) // 2)
        assert not any(name[0].startswith("@") for z in entries for key in z.data for name in key)
        self.items[tag].append((dimension, entries))

    def ge(self, tag, value):
        self.put(tag, 1, [value])

    def equal(self, tag, value):
        self.put(tag, 0, [value])

    def matrix(self, tag, items, fn):
        seq = list(items)
        self.put(tag, len(seq), [fn(x, y) for i, x in enumerate(seq) for y in seq[: i + 1]])

    def gram(self, tag, vec, function=lambda z: z, weight=1):
        self.matrix(tag, vec, lambda a, b: function(a * b * weight))

    def state(self, key, tag, vec, extra=1, hits=None):
        self.gram(tag, vec, lambda z: avg(z, int(key in "hq"), hits), WEIGHT[key] * extra)

    def states(self):
        for key, label in zip("wvdhq", "wvdho"):
            local = Y if key in "hq" else X

            def coords(deg):
                return [product(p, local) for p in basis(deg)] + [U, J]

            vec = (
                coords(3)
                + [p * w for p in (1, local(1), local(2), local(1) ** 2) for w in (e, v)]
                + [local(1) ** 4, site(3), site(4)]
            )
            self.state(key, "state " + label, vec)
            self.state(key, "fourth " + label, coords(4))
        for key in "wvh":
            local = Y if key == "h" else X
            vec = [1, local(1), local(2), local(1) ** 2, e, v]
            self.state(key, "residual " + key, vec, RESIDUAL if key == "h" else U)
            if key != "h":
                self.state(key, "smaller rank " + key, vec, 1 - Fm - h + rho * J)

    def traces(self):
        base = [1, q, q * q, e, v, site(2, "marks"), u0, u1]
        for key in "wvdhq":
            local = Y if key in "hq" else X
            vec = base + [local(1), q * local(1), local(2), local(1) ** 2, U, J]
            extra = [q * Z, Z, Z**2, Z * local(1)]
            for j in (0, 1, 2):
                suffix = str(j) + key
                self.state(key, "trace " + suffix, vec + extra if j == 1 else vec, hits=j)
                if key in "wvh":
                    ps = [1, q, e, v, u0, u1, local(1)]
                    self.state(
                        key,
                        "trace positive " + suffix,
                        [ps, ps + [Z], [1]][j],
                        RESIDUAL if key == "h" else U,
                        j,
                    )

    def scalars(self):
        interval = (c0 - C) * (j0 + C)
        vec = [C, C**2, C**3, C**4]
        self.gram("power", vec, site_value)
        self.gram("power cap", vec[:3], site_value, interval)
        vec = [1, C, C**2, C**3]
        self.gram("power mass", vec, site_value, 1 / r)
        self.gram("power support", vec[:3], site_value, interval / r)
        self.matrix(
            "power covariance", [2, 3], lambda i, j: v * site(i + j) - site(i + 1) * site(j + 1)
        )
        self.gram(
            "scalars",
            [1, e, v, site(3), site(4), e * e, e * v, v * v]
            + [avg(JOINT[i]) for i in (5, 6, 10, 11)],
        )
        self.ge("clique gap", h - Q(264, 1000))
        for quantity, (lo, u) in [(e, self.er), (v, self.vr)]:
            for diff in (quantity - lo, u - quantity, (u - quantity) * (quantity - lo)):
                self.gram("range", [1, e, v], weight=diff)
