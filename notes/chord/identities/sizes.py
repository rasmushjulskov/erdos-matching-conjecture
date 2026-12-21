"""Column bounds from integer partitions of the draw positions.

The number of set partitions of a given shape is n! / prod (j!)^a_j a_j!.
This calculation uses neither set partition enumeration nor the recurrence
of the independent integer verifier.
"""

from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import ceil, factorial, isqrt, prod

from formal import basis
from tests import FEATURES


def root(n):
    v = isqrt(n)
    return v + int(v * v < n)


def multiplicity(shape):
    den = prod(factorial(i) ** k * factorial(k) for i, k in Counter(shape).items())
    n, rem = divmod(factorial(sum(shape)), den)
    assert not rem
    return n


@cache
def powers(cap, variance):
    w = Q(5, 4) * variance
    table = [1]
    shapes = basis(8)
    for d in (2, 4, 6, 8):

        def bound(pattern):
            return sum(multiplicity(z) * w ** len(z) * cap ** (d - 2 * len(z)) for z in pattern)

        line = bound(z for z in shapes if sum(z) == d and min(z) >= 2)
        squares = bound(z for z in shapes if sum(z) == d // 2)
        value = ceil(max(line, squares))
        table.extend([root(value * table[-1]), value])
    return tuple(table)


def limits(cols, cap, variance, area):
    assert (
        (cap, variance) == (Q(5, 2), Q(9, 4))
        if area == "four"
        else 1 <= cap < Q(5, 2) and 1 <= variance < Q(9, 4)
    )
    table = powers(cap, variance)

    def norm(p):
        return root(table[2 * sum(p)])

    def moment(p, fields):
        assert all(i > 0 for i in p) and set(fields) <= {"J", "U"}
        if len(fields) == 0:
            return table[sum(p)]
        if len(fields) == 1:
            return 2 * norm(p)
        assert len(fields) == 2 and not p
        return 4

    def bound(key):
        tag, *rest = key
        if tag in {"e", "h1", "z0", "z1", "p0", "p1", "t0", "t1", "rmean", "anchor"}:
            assert not rest
            return 1
        if tag in {"sep", "z"}:
            return cap
        if tag == "v":
            return variance
        if tag == "power":
            (j,) = rest
            assert j >= 2
            return variance * cap ** (j - 2)
        if tag == "top":
            (j,) = rest
            assert j >= 1
            return cap**j
        if tag == "raw":
            flag, p = rest
            assert flag in ("g", "h")
            return moment(p, ())
        if tag == "field":
            flag, z, p = rest
            assert flag in ("g", "h", "w")
            return moment(p, (z,))
        if tag == "square":
            flag, z, u = rest
            assert flag in ("d", "w", "v")
            return moment((), (z, u))
        if tag == "bin":
            flag, c, i, p, fields = rest
            assert flag in ("p", "h", "o", "w", "d") and c in (0, 1) and 0 <= i and (not i or c)
            return 4 * cap**i * moment(p, fields)
        if tag in ("first", "move"):
            i, j = rest
            assert 0 <= j <= i < len(FEATURES)
            return norm(FEATURES[i][1]) * norm(FEATURES[j][1])
        raise ValueError(key)

    return {col: ceil(prod(map(bound, col))) for col in cols}
