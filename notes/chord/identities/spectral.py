"""Projection tests, expressed using T and H before passing to (G,H)."""

from fractions import Fraction as Q
from functools import cache

from formal import atom
from population import (
    H,
    G,
    U,
    J,
    u,
    m,
    r,
    N,
    s,
    s0,
    h,
    g,
    b,
    B,
    A,
    rho,
    e,
    v,
    q,
    outside,
    Dm,
    count_prob,
)
from expect import integration as avg
from tests import JOINT


@cache
def covariance(i, j):
    x, y = JOINT[i], JOINT[j]
    return avg(x * y) - avg(x) * avg(y)


@cache
def joint(i, j, kind):
    i, j = max(i, j), min(i, j)
    if kind == "cov" or j < 3:
        # P_j is affine, so the two operators leave its centred part fixed.
        return covariance(i, j)
    if kind == "first":
        if j == 3:
            return b * covariance(i, 0)
        if i == j == 4:
            return atom("h1")
    elif kind == "move":
        if j == 3:
            return b * avg(JOINT[i] * (U - u))
        if j == 4:
            return avg(JOINT[i] * J)
    else:
        raise ValueError(kind)
    return atom(kind, i, j)


def back(M, i, j):
    """Congruence by the change of basis G=(T-BH)/A."""
    coord = ((1 / A, -B / A), (0, 1))
    return sum(coord[i][a] * coord[j][b] * M[a][b] for a in range(2) for b in range(2))


@cache
def base(i, j, kind):
    if kind == "cov":
        if i == j == 1:
            return (r - 1) * (N - r) / (r * (N - r + 1)) * h * (1 - h)
        return avg((G, H)[i] * (G, H)[j]) - (g, h)[i] * (g, h)[j]
    if kind == "square":
        f = (b * (U - u), J)
        return back([[avg(x * y) for y in f] for x in f], i, j)
    return back([[joint(i, j, kind) for j in (3, 4)] for i in (3, 4)], i, j)


# The projection onto the centred count uses exactly one direction.
var = s * m * (1 - m / N)
top = atom("anchor")
count = (var, (b * s0 * q - B * top) / A, top)
prob = count_prob[0]
centered = tuple(prob[i] * (i - r * m / N) for i in (0, 1))


def count_linear(i, j):
    if min(i, j) == 0:
        return count[max(i, j)]
    return base(i - 1, j - 1, "first")


def anchor(i, j, kind):
    if i < j:
        return anchor(j, i, kind)
    if i < 2:
        return base(i, j, kind)
    z = i - 2
    if kind == "first":
        other = count[j + 1] if j < 2 else centered[j - 2]
        return centered[z] * other / var
    if j < 2:
        expr = ((G - g, H - h) if kind == "cov" else ((b * (U - u) - B * J) / A, J))[j]
        return prob[z] * avg(expr, 0, z)
    if kind == "cov":
        return prob[z] * (int(i == j) - prob[j - 2])
    assert kind == "move"
    # Among N-r labels there are m-z marks. The zero-hit probability
    # at z=1 is D(m,r). At z=0 one additional label is forbidden.
    n = outside - r + z
    no_hit = Dm if z else Dm * (n + 1 - r) / (n + 1)
    one_hit = no_hit * (m - z) * r / (n - r + 1)
    return prob[z] * (prob[j - 2] - (no_hit, one_hit)[j - 2]) / rho


class Spectral:
    def band(self, tag, ids, fn, square=False):
        a = (r - 1) / (N - r - 1)
        b0 = a * (r - 2) / (N - r - 2)

        def entry(i, j, index):
            return fn(i, j, ("cov", "move", "square")[index]) - fn(i, j, "first")

        self.matrix(tag + " lower", ids, lambda i, j: entry(i, j, 1) + a * entry(i, j, 0))
        self.matrix(tag + " upper", ids, lambda i, j: b0 * entry(i, j, 0) - entry(i, j, 1))
        if square:
            self.matrix(
                tag + " square",
                ids,
                lambda i, j: a * b0 * entry(i, j, 0) + (b0 - a) * entry(i, j, 1) - entry(i, j, 2),
            )
            self.matrix(
                tag + " mixed",
                [(i, lo) for lo in (0, 1) for i in ids],
                lambda x, y: entry(x[0], y[0], x[1] + y[1]),
            )

    def spectral(self):
        self.matrix("linear", range(2), lambda i, j: base(i, j, "first"))
        self.band("base", range(2), base, True)
        energy = sum(
            x * y * base(i, j, "cov") for i, x in enumerate((A, B)) for j, y in enumerate((A, B))
        )
        self.ge("total energy", energy - b * b * v)
        self.ge("ordered projections", base(0, 1, "first"))
        self.ge("first", b * b * v - Q(3, 400) / m - Q(11, 100) * e)
        for flag in (H, G - H):
            self.ge("residual cap", avg(flag * U * (A - rho * b * U)))
        self.matrix(
            "joint linear",
            [i for i in range(len(JOINT)) if i != 3],
            lambda i, j: joint(i, j, "first"),
        )
        self.band("joint", range(3, len(JOINT)), joint)
        if self.interval:
            self.matrix("count linear", range(3), count_linear)
            self.band("anchor", range(4), anchor)
