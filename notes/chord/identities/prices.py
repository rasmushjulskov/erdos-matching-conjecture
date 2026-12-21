"""Budgets per site and the two secants for a point outside the marks."""

from fractions import Fraction as Q
from functools import cache

from formal import atom, local, pol
from population import (
    C,
    Z,
    G,
    H,
    X,
    Y,
    N,
    s,
    s0,
    r,
    t,
    k,
    m,
    A,
    B,
    b,
    Bt,
    a,
    E,
    d,
    phi,
    dt,
    ft,
    count_prob,
    prices,
    point_prices,
    outside,
    scales,
    losses,
    mass,
    gain,
    cp,
    q,
    sep,
    z,
    center,
    site,
    u0,
    u1,
    t0,
    t1,
    p0,
    p1,
    e,
    v,
)
from expect import integration as avg


@cache
def site_sum(terms, group):
    """Sum over i in a group, without s. A link is a conditional
    acceptance probability. A hit is the probability of failure and
    containing i on a row with one mark, conditional on that count."""
    slope = terms.count(("@site",))
    other = [key for key in terms if key != ("@site",)]
    if not other:
        return site(slope, group) / s
    ((tag, j),) = other
    row, accept = [(X, G), (Y, H)][j]
    local_sum = row(slope)
    if tag == "@link":
        assert group == "outside"
        return outside / (r - j) * avg(accept * local_sum, j, 0)
    assert tag == "@hit"
    power = Z**slope if group == "marks" else local_sum - Z**slope
    return avg((1 - accept) * power, j, 1)


def over_sites(poly, group="outside"):
    return pol(poly).apply(lambda terms: site_sum(terms, group))


def budget(group):
    # Subtract at most one mark. All other failure charges remain.
    margin = s * (cp - C)
    for j, (empty, single) in enumerate(count_prob):
        paid = single * local("hit", j)
        if group == "outside":
            paid += empty * (r - j) / outside * (1 - local("link", j))
        margin -= point_prices[j] * paid
    return margin


def interpolate(p, t, at_one, at_all):
    # Endpoints at one failure and all failures.
    right = (m * t - p) / (m - 1)
    return (p - right) * at_one + right * at_all


def link_test(strong, uniform=False):
    """Increments above the zero-failure cost."""
    increase = 0
    for j, (ej, w, tj, pj) in enumerate([(d, (1 - phi) / d, t0, p0), (phi, 1, t1, p1)]):
        omit = 1 - (t - j) / outside
        tail = (tj if uniform else tj - local("hit", j)) / omit
        if not strong:
            price = (1 - ej) * tail
        else:
            yes = (pj - (1 - omit)) / omit
            free = k * t - 1 - m
            one = ej * (free + 1) / (free + 1 - (t - j))
            price = interpolate(yes, tail, one - ej, 1 - ej)
        increase += w * price
    if uniform:
        return cp - E / (s * k * b) * (A + B * (N - r) / (N - t) - a * increase / (1 - phi))
    return increase - (1 - phi) * local("link", 0) - phi * local("link", 1)


class Prices:
    def links(self):
        self.upper, self.sharp = link_test(False, True), link_test(True, True)
        self.ge("link point", self.sharp - z)
        self.ge("link point", self.upper - z)
        for tag, w in [
            ("exterior budget", budget("outside")),
            ("link cost", s * link_test(False)),
            ("link sharp", s * link_test(True)),
        ]:
            self.ge(tag, over_sites(w) / r)
            self.gram(tag, [1 / r, C, C**2], over_sites, w)
        for tag, w in [
            ("mark budget", 1),
            ("mark budget cap", self.Cu - C),
            ("mark budget floor", C - sep),
        ]:
            self.gram(tag, [1, C], lambda x: over_sites(x, "marks"), w * budget("marks"))
        for j, (row, accept) in enumerate([(X, G), (Y, H)]):
            for count in (0, 1):

                def covariance(n):
                    local_sum = row(n) - count * Z**n
                    mean = site(n, "outside") / (s * outside)
                    return avg(accept * (local_sum - (r - j - count) * mean), j, count)

                u, w = covariance(1), covariance(2)
                self.ge("ordered link", u)
                self.ge("ordered link", (z + center) * u - w)
                self.ge("ordered link", w - (-self.Ju + center) * u)
            self.ge("ordered mark", avg((1 - accept) * (q - Z), j, 1))

    def costs(self):
        c = self.Cu
        lo, hi = self.interval
        for prob in (u0, u1, t0, t1, p0, p1):
            self.ge("probability", prob)
            self.ge("probability", 1 - prob)
        for p, cost in [(p0, t0), (p1, t1)]:
            self.ge("at least one", p - cost)
            self.ge("at most all", cost - p / m)
        self.ge("weakest failure", p1 - p0)
        self.ge("positive gap", mass - (Q(1, 25) if self.area == "four" else 1 / (2 * k)))
        self.ge("exterior range", (hi - mass) * (mass - lo))
        self.ge("top range", (q - sep) * (c - q))
        # Count each failure at its actual point price. Multiplicity one,
        # at least two, or no more than the layer size respectively.
        all_marks = s0 * (cp - q)
        paid = [prices[j] * part for j, part in enumerate((t0, t1))]
        minimum, maximum, last = 0, 0, 0
        for j, per in enumerate(point_prices):
            w = per / scales[j]
            minimum += w * (paid[j] + 2 * (losses[j] - paid[j]))
            maximum += w * (r - j) * losses[j]
            last += w * prices[j] * (p0, p1)[j] / m
        self.ge("largest loss", (maximum - all_marks) / r)
        ext = Q(1, 30) if self.area == "four" else Q(1, 20 if self.area in ("y", "corner") else 25)
        signs = [
            losses[0] - paid[0],
            losses[1] - paid[1],
            all_marks - minimum,
            u0 - u1,
            t1 - t0,
            mass - lo,
            hi - mass,
            u0 - lo,
            hi / (1 - Bt) - u0,
            1 - u0 - p0,
            1 - u1 - p1,
            c - q,
            cp - sep - last / s,
            gain - ext,
        ]
        for x in signs:
            self.ge("loss", x)
            for y in (
                e - self.er[0],
                self.er[1] - e,
                v - self.vr[0],
                self.vr[1] - v,
                c - q,
                q,
                mass - lo,
                hi - mass,
            ):
                self.ge("loss product", x * y)

    def selector(self):
        def power(h):
            return (1 - Bt) * interpolate(p0, t0, dt**h, 1) + Bt * interpolate(p1, t1, ft**h, 1)

        z = atom("rmean")
        gap = Bt - (1 + 1 / (2 * m)) * z
        norm = (1 if self.area == "four" else Q(3, 4)) / m
        self.ge("selector", z)
        self.ge("selector", power(1) - z)
        self.ge("selector", gap)
        self.put("selector", 3, [power(2), z, 1, gap, 0, norm**2 * (1 / self.interval[0] - 1)])
