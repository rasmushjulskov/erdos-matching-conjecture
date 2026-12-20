"""Cross-check the exterior bound on literal subsets and normalized harmonic blocks."""

from itertools import combinations
from math import comb, prod
from fractions import Fraction as Q
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from emc_exact import preset
from gap import params


def weights(m, t):
    n = (m + 1) * t
    p = Q(1, 2 * m)
    D, F, B = params(m, t)
    E = params(m + 1, t + 1)[1]
    assert Q(1, 3) <= B < Q(1, 2) and D >= Q(1, m) and E > Q(9, 25)
    assert F <= Q(7, 6) * E
    assert 1 / D == prod(Q((m - 1) * t + i, (m - 1) * (t - 1) + i) for i in range(t))
    assert F / params(m, t + 1)[1] == prod(
        1 + Q(m - j, (m * t - j) * ((m - 1) * (t + 1) - j + 1)) for j in range(1, m)
    )
    assert params(m, t + 1)[1] / E == prod(
        1 + Q(i, (m * t + i) * ((m - 1) * (t + 1) + i)) for i in range(t + 1)
    )
    for j in (t, t - 1):
        for a in (1, 2):
            vals = [
                Q(comb(m * t - 1 - j, m - d), comb(m * t - 1, m - d)) ** a / d
                for d in range(1, m + 1)
            ]
            direct = [Q(comb(m*(t-1)-1+d,j),comb(m*t-1,j))**a for d in range(1,m+1)]
            assert direct == [(i+1)*v for i,v in enumerate(vals)]
            assert all(u+w >= 2*v for u,v,w in zip(direct,direct[1:],direct[2:]))
            assert max(vals) == max(vals[0], vals[-1])
    for d in range(1, min(11, t + 1)):

        def ratio(a):
            return Q(comb(a, d), comb(n - a, d))

        # M = -K - pL when degree is odd, with squared norm taken below.
        # T is K+pL in the orthonormal two-level coordinates.
        a, b, c = ratio(t + 1), ratio(t), ratio(t - 1)
        u = (-1) ** d * (1 - B) * a + p
        v = (-1) ** d * B * b + p
        # T00=sqrt(b/a)u; T11=sqrt(c/b)v; T01,T10 are disjoint multipliers.
        trace = b / a * u * u + c / b * v * v + B * (1 - B) * (a * c + b * b)
        det2 = c / a * (u * v - B * (1 - B) * a * b) ** 2
        bound = Q(3, 4 * m) ** 2
        assert trace <= 2 * bound and bound**2 - bound * trace + det2 >= 0, (m, t, d)
    return B


def actual(k, r):
    m, t = k - 1, r - 1
    P = range(m, k * r - 1)
    ca = range(m)
    B = params(m, t)[2]
    count = 0
    for name in ["star", "clique", "hm", "chm", *[f"frankl:{i}" for i in range(2, r)]]:
        G = preset(k, r, name)

        def upper(y):
            return tuple(sorted(y)) in G

        def lower(y):
            if name == "clique":
                return False
            if name == "star":
                return min(y) < m
            if name == "chm":
                return sorted(y) == list(range(t))
            if name == "hm":
                return min(y) < m - 1 or (
                    m - 1 in y and any(z in y for z in range(m, m + r))
                )
            j = int(name.split(":")[1])
            return sorted(y)[j - 1] < k * j - 1

        for a, selected in enumerate((upper, lower)):
            for x in combinations(P, r - a):
                if not selected(x):
                    continue
                vals = []
                for b, test in enumerate((upper, lower)):
                    d = t - b
                    for y in combinations(x, d) if a == b else ():
                        assert all(test((c, *y)) for c in ca)
                    counts = [
                        sum(not test((c, *y)) for c in ca)
                        for y in combinations(set(P) - set(x), d)
                    ]
                    val = sum(
                        Q(comb(m * t - 1 - d, m - u), comb(m * t - 1, m - u))
                        for u in counts
                        if u
                    )
                    vals.append(val / len(counts))
                assert (1 - B) * vals[0] + B * vals[1] >= B, (k, r, name, x)
                count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    sample = [(m, t) for m in [*range(4, 21), 40, 80] for t in [*range(2, 20), 30, 100]]
    for m, t in sample:
        weights(m, t)
    print("Exact endpoint, rank ratio and operator checks", len(sample))
    print(
        "Literal exterior rows checked",
        sum(actual(*q) for q in [(5, 3), (5, 4), (6, 3)]),
    )
