"""Exact LS oracle. Families are sets of increasing, zero-based tuples."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import comb


def star_size(q, k, rank):
    return comb(q, rank) - comb(q - k + 1, rank)


def constants(k, r):
    q = k * r - 1
    g = Fraction(star_size(q, k, r), comb(q, r))
    h = Fraction(star_size(q, k, r - 1), comb(q, r - 1))
    return g, h, (1 - g) / h


def evaluate(k, r, g_size, h_size):
    q = k * r - 1
    gs, hs, lam = constants(k, r)
    g = Fraction(g_size, comb(q, r))
    h = Fraction(h_size, comb(q, r - 1))
    value = g + lam * h
    return dict(
        k=k,
        r=r,
        q=q,
        g_size=g_size,
        h_size=h_size,
        g_star=gs,
        h_star=hs,
        lambda_kr=lam,
        mu_g=g,
        mu_h=h,
        value=value,
        slack=1 - value,
        violation=value > 1,
    )


def frankl_index(name, r):
    if name.startswith("frankl:"):
        i = int(name[7:])
        if 1 <= i <= r:
            return i
    raise ValueError("expected clique, star, hm, chm, or frankl:I with 1 <= I <= r")


def preset(k, r, name):
    q = k * r - 1
    layer = combinations(range(q), r)
    if name == "clique":
        return set(layer)
    if name == "star":
        return {x for x in layer if x[0] < k - 1}
    if name == "hm":
        # k-2 free centers, then a Hilton-Milner family with exceptional edge B.
        b = tuple(range(k - 1, k - 1 + r))
        return {x for x in layer if x[0] < k - 2 or x == b or (x[0] == k - 2 and x[1] <= b[-1])}
    if name == "chm":
        # The last vertex of Q may only occur with a point of the fixed core.
        return {x for x in layer if x[-1] < q - 1 or x[0] < r - 1}
    i = frankl_index(name, r)
    return {x for x in layer if x[i - 1] < k * i - 1}


def preset_sizes(k, r, name):
    """Closed counts for large parameters (including the Pell tie)."""
    q = k * r - 1
    if name == "clique" or name == f"frankl:{r}":
        return comb(q, r), 0
    if name in ("star", "frankl:1"):
        return star_size(q, k, r), star_size(q, k, r - 1)
    if name == "chm":
        # Only the whole core blocks a partition while having full link.
        return comb(q, r) - comb(q - r, r - 1), 1
    if name == "hm":
        # H meets a free center, or contains the pivot and meets B.
        tail = q - (k - 1) - r
        return (
            star_size(q, k, r) - comb(tail, r - 1) + 1,
            star_size(q, k, r - 1) - comb(tail, r - 2),
        )
    i = frankl_index(name, r)
    m = k * i - 1

    # Insertion forces >= i prefix points, leaving < (k-1)i for a matching.
    def size(t):
        return sum(comb(m, j) * comb(q - m, t - j) for j in range(i, t + 1))

    return size(r), size(r - 1)


def predecessors(x):
    for i, v in enumerate(x):
        if v and (i == 0 or x[i - 1] < v - 1):
            yield x[:i] + (v - 1,) + x[i + 1 :]


def family_from_json(k, r, data):
    if isinstance(data, dict):
        data = data.get("best", data)
    if isinstance(data, dict):
        data = data.get("family")
    if not isinstance(data, list):
        raise ValueError("expected a JSON list of r-sets or a search candidate")
    g = set()
    for x in data:
        if (
            not isinstance(x, list)
            or len(x) != r
            or any(type(v) is not int or not 0 <= v < k * r - 1 for v in x)
            or sorted(set(x)) != x
            or tuple(x) in g
        ):
            raise ValueError(f"invalid or duplicate r-set: {x!r}")
        g.add(tuple(x))
    if any(p not in g for x in g for p in predecessors(x)):
        raise ValueError("family is not left-shifted")
    return g


def matching_oracle(g, r):
    """Return one partition into members of G, or None, on each queried subset."""

    @lru_cache(maxsize=65536)
    def partition(points):
        if len(points) == r:
            return (points,) if points in g else None
        for rest in combinations(points[1:], r - 1):
            x = (points[0],) + rest
            if x in g:
                witness = partition(tuple(v for v in points[1:] if v not in rest))
                if witness is not None:
                    return (x,) + witness
        return None

    return partition


def b1(k, r, g):
    q = k * r - 1
    partition = matching_oracle(g, r)
    h = set()
    for y in combinations(range(q), r - 1):
        outside = tuple(v for v in range(q) if v not in y)
        if all(tuple(sorted(y + (v,))) in g for v in outside) and partition(outside) is None:
            h.add(y)
    partition.cache_clear()
    return h


def incidence(family, degree):
    return Counter(t for x in family for t in combinations(x, degree))


def residuals(k, r, g, h):
    if k < 3:
        raise ValueError("R_G requires k >= 3 (no disjoint r-set at k=2)")
    n = (k - 1) * r - 1
    a = Fraction(1, comb(n, r))
    b = constants(k - 1, r)[2] / comb(n, r - 1)

    # Inclusion-exclusion over subsets of X counts disjoint members in each layer.
    def counts(family):
        return [incidence(family, j) for j in range(r + 1)]

    def disjoint(x, table):
        return sum(
            (-1) ** j * sum(row[t] for t in combinations(x, j)) for j, row in enumerate(table)
        )

    upper, lower = counts(g), counts(h)
    return {x: 1 - a * disjoint(x, upper) - b * disjoint(x, lower) for x in g}


def eigenvalue(q, a, b, j):
    """K_{a,b} on the unscaled subset-sum lifts of a degree-j harmonic."""
    if q - a < b:
        return None
    if j > b:
        return Fraction(0)
    return (-1) ** j * Fraction(comb(b, j), comb(q - a, j))


def projections(q, a, b, f, u):
    """<f_j, lift_a(u_j)>_a, with uniform probability on layer a.

    Take the dot product of the t-subset incidence counts of f and u.
    On a degree-j lift, down from b to t and up to a multiplies by
    C(q-t-j,b-t) C(a-j,t-j). Solve the triangular system in increasing t.
    """
    result = []
    for t in range(min(a, b, q - a, q - b) + 1):
        left = incidence(f, t)
        right = left if f is u else incidence(u, t)
        dot = sum(v * right[s] for s, v in left.items())
        value = Fraction(dot, comb(q, a))
        for j, previous in enumerate(result):
            value -= previous * comb(q - t - j, b - t) * comb(a - j, t - j)
        result.append(value / comb(q - 2 * t, b - t))
    return result


def spectrum(k, r, g, h):
    q = k * r - 1
    eg = projections(q, r, r, g, g)
    if k == 2:
        eg.append(Fraction(0))  # no degree r on the (2r-1)-point slice
    eh = projections(q, r - 1, r - 1, h, h) + [Fraction(0)]
    cross = projections(q, r, r - 1, g, h) + [Fraction(0)]
    for j in range(r + 1):
        kg = eigenvalue(q, r, r, j)
        kh = eigenvalue(q, r, r - 1, j)
        slack = None
        if k >= 3:
            slack = Fraction(len(g), comb(q, r)) if j == 0 else 0
            slack -= kg * eg[j] + constants(k - 1, r)[2] * kh * cross[j]
        yield j, kg, kh, eg[j], eh[j], cross[j], slack
