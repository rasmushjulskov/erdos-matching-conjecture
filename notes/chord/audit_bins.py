"""Exact forward and reverse deletion laws, and a wrong-conditioning test."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import comb


def flags(k, r):
    # Enumerate (upper row, deleted point) in both directions. Each
    # identity of atomic weights holds against every function on flags.
    n, m = k*r-1, k-1
    marks, tail = range(m), range(m, n)
    counts = [Counter(), Counter()]
    seen = 0
    for X in combinations(range(n), r):
        d = sum(i < m for i in X)
        if d > 1:
            continue
        for i in X:
            counts[d][X, i] += 1
            seen += 1
    for j in (0, 1):
        total = len(counts[j])
        assert total == r*comb(m, j)*comb(n-m, r-j)
        # A new exterior label is inserted, preserving the number of marks.
        denom = comb(m, j)*comb(n-m, r-1-j)*(n-m-r+1+j)
        assert Q(r-j, r*denom) == Q(1, total)
        for A in combinations(marks, j):
            for Y in combinations(tail, r-1-j):
                for i in tail:
                    if i not in Y:
                        X = A+tuple(sorted(Y+(i,)))
                        counts[j][X, i] -= 1
        if j:
            # The deleted label was the unique mark.
            assert Q(1, r*comb(n-m, r-1)*m) == Q(1, total)
            for Y in combinations(tail, r-1):
                for i in marks:
                    counts[j][(i,)+Y, i] -= 1
        assert set(counts[j].values()) == {0}
    return seen


def star(k, r):
    # Compute the two fields from scratch on each disjoint neighbourhood.
    n, m = k*r-1, k-1
    ground = set(range(n))
    def b(s):
        a = comb(s*r-s, r)
        c = comb(s*r-1, r)
        d = comb(s*r-1, r-1)
        return Q(a*d, a*d+c*(d-comb(s*r-s, r-1)))
    A, B, x, rho = 1-b(m), b(m), Q(1, m), Q(r, n-r)
    h = Q(comb(n, r-1)-comb(n-m, r-1), comb(n, r-1))
    by_lower, by_upper = Counter(), Counter()
    seen, missed = 0, 0
    residual = {}
    for X in combinations(range(n), r):
        j = sum(i < m for i in X)
        if not j:
            continue
        if j not in residual:
            others = list(combinations(sorted(ground.difference(X)), r))
            kg = Q(sum(Z[0] < m for Z in others), len(others))
            kh = Q(sum(Y[0] < m for Z in others for Y in combinations(Z, r-1)), len(others)*r)
            U = (A-A*kg-B*kh)/(rho*b(k))
            J = (h-kh)/rho
            residual[j] = U-((1-x/r)*(A-h)+x*J)/b(k)
        for Y in combinations(X, r-1):
            if Y[0] < m:
                seen += 1
                by_lower[Y] += residual[j]
                by_upper[j] += residual[j]
                missed += residual[j] < 0
    assert len(by_lower) == comb(n, r-1)-comb(n-m, r-1)
    assert min(by_lower.values()) >= 0
    # The smaller upper family is the star on m-1 labels in mr points.
    # Deleting its last point increases its lower density from full to link.
    full = 1-Q(comb(m*r-m+1, r-1), comb(m*r, r-1))
    link = 1-Q(comb(m*r-m, r-1), comb(m*r-1, r-1))
    gap = (B-x)*(link-full)/(rho*b(k))
    assert {v/(m*r) for Y, v in by_lower.items() if Y[1] >= m} == {gap}
    assert (gap == 0) == (k == 3)
    if (k, r) == (4, 3):
        assert gap == Q(137, 4347)
        print("PASS strict lower mean for k=4 r=3, one mark in Y,", str(gap))
    assert by_upper[1] < 0 and missed > 0
    if (k, r) == (3, 3):
        assert residual == {1: Q(-23, 120), 2: Q(23, 24)}
        assert by_upper[1]/(r*m*comb(n-m, r-1)) == Q(-23, 180)
        print("PASS k=3 r=3, one marked point in Y, residues",
              str(residual[1]), "and", str(residual[2]), "in ratio 5 to 1")
        print("REJECT conditioning on one marked point in X, weighted mean -23/180")
    return seen, missed


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    tests = [(k, 3) for k in range(3, 10)] + [(3, 4), (3, 5), (4, 4), (4, 5), (5, 4)]
    print("PASS", sum(flags(k, r) for k, r in tests),
          "oriented flags, uniform mass in both directions for", len(tests), "parameter pairs")
    signs = [star(k, r) for k, r in tests]
    print("PASS", sum(x for x, _ in signs), "star flags on positive lower rows,",
          sum(y for _, y in signs), "negative pointwise residuals")
