"""Recompute the deletion bound and off-row identity on literal shifted families."""

from fractions import Fraction as Q
from itertools import combinations
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from emc_exact import preset, b1, constants


def check(k, r):
    m, t = k - 1, r - 1
    n = k * r - 1
    P = range(m, n)
    x, y = Q(1, m), Q(1, r)
    d, f = [1 - a for a in constants(k, t)[:2]]
    gs, hs, lam = constants(m, r)
    B = lam / (1 + lam)
    S = B * (1 - x * ((1 - hs) + hs / (1 - y)))
    nu = B * (1 - hs) * (1 - x) / S
    upper = list(combinations(P, r))
    lower = list(combinations(P, t))
    count = 0
    links = 0
    for name in ["star", "hm", "chm", "clique", *[f"frankl:{l}" for l in range(2, r)]]:
        g = preset(k, r, name)
        h = b1(k, r, g)

        def W(row):
            return (1 - nu) * int(row in g) + nu * Q(
                sum(a in h for a in combinations(row, t)), r
            )

        u1 = Q(sum(z in h for z in lower), len(lower))
        values = {a: W(a) for a in upper}
        for i in P:
            # check before using any score assumption
            eps = []
            ui = []
            for j, fam in enumerate((g, h)):
                small = list(combinations([v for v in P if v != i], t - j))
                eps.append(
                    Q(
                        sum((c, *Y) not in fam for c in range(m) for Y in small),
                        m * len(small),
                    )
                )
                ui.append(
                    Q(sum(tuple(sorted((i, *Y))) in fam for Y in small), len(small))
                )
            assert (1 - f) * ui[0] + f * ui[1] <= (1 - f) * (
                (1 - d) / d * eps[0] + eps[1]
            )
            omega = 1 - y * (1 + x)
            assert sum(v for a, v in values.items() if i in a) / comb(
                k * t - 1, r - 1
            ) == (1 - nu) * ui[0] + nu * (omega * ui[1] + (1 - omega) * u1)
            links += 1
        for X, v in values.items():
            if v == 0:
                continue
            R = sorted(set(range(n)) - set(X))
            score = loss = Q(0)
            for w, j, fam in [(1 - B, r, g), (B, t, h)]:
                rows = list(combinations(R, j))
                score += w * Q(sum(Z in fam for Z in rows), len(rows))
                loss += w * Q(sum(Z[0] < m and Z not in fam for Z in rows), len(rows))
            gain = (
                S * sum(values[z] for z in combinations(R[m:], r)) / comb(k * t - r, r)
            )
            assert B - S + gain - loss == score - (1 - B) <= 0
            count += 1
    print(k, r, "exterior links", links, "accepted rows", count)


def odd_check():
    # A pure degree-three direction. All linear coefficients vanish but
    # dropping the higher odd terms changes the sign test for covariance.
    n = 28
    rows = list(combinations(range(n), 3))
    def harmonic(X):
        return ((int(0 in X)-int(1 in X)) * (int(2 in X)-int(3 in X))
                * (int(4 in X)-int(5 in X)))
    vals = {row: harmonic(row) for row in rows if harmonic(row)}
    assert len(vals) == 8 and sum(vals.values()) == 0
    assert all(sum(a for X,a in vals.items() if i in X) == 0 for i in range(n))
    pairs = sum(a*b for X,a in vals.items() for Y,b in vals.items() if set(X).isdisjoint(Y))
    loss = -Q(pairs, 2 * len(rows) * comb(n-3,3))
    assert loss == Q(4, comb(n,3)*comb(n-3,3)) and 0 < loss < Q(3,n-3)**3
    print("degree three loss for W=(1+D)/2", loss)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    odd_check()
    for p in [(3, 3), (4, 3), (5, 3), (6, 3), (4, 4), (5, 4)]:
        check(*p)
