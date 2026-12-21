"""One squared test for both exterior densities, matching Sections 5 and 9."""

from fractions import Fraction as Q
from math import comb


def lower(m, t):
    """Probability of avoiding m-1 fixed labels on the lower layer."""
    return Q(comb(m * (t - 1), t - 1), comb(m * t - 1, t - 1))


def signs(m, t):
    """The column t=8 includes all larger ranks."""
    assert 3 <= m <= 14 and 2 <= t <= 8
    Y = Q(1, t)
    F = lower(m, t)
    E = lower(m + 1, t + 1)
    if t == 8:
        y = Q(0)
        D = B = Q(m - 1, m) ** (m - 1)
        b = Q(3, 7) if m == 3 else (1 - Y) * B / (1 - Y * B)
        e = Q(m, m + 1) ** m
    else:
        y, e = Y, E
        D = (1 - Y) * F
        b = B = D / (1 - Y * F)
    assert 0 < b <= B < 1 and 0 < e <= E < 1
    M = max(Q(1), (1 - e) / (1 - B))
    v0 = (1 - b) * m / ((1 - E) * (1 + y))
    v1 = (m + Y) * B / e
    C, J = (max(v0 * max(D**h, Q(1, m)), v1 * max(F**h, Q(1, m))) for h in (1, 2))
    qp = Q(1, 25) if m == 3 else Q(1, 2 * (m + 1))
    qw = Q(1, 30) if m == 3 else Q(1, 25) if t < 4 else Q(1, 20)
    q = max(M * qp, qw)
    U = M if m == 3 else Q(9, 16) * M
    L = m + Q(1, 2)
    S = m * b - L * q * C
    return S, S**2 - U * (J - q * C**2), L * S - U * C


def check():
    if not __debug__:
        raise RuntimeError("Assertions required")
    results = [(m, t, signs(m, t)) for m in range(3, 15) for t in range(2, 9)]
    assert len(results) == 84
    for j in range(3):
        value, m, t = min((z[j], m, t) for m, t, z in results)
        assert value > 0
        print("sign", j + 1, "minimum", value, "at", m, t)
    print("PASS 72 finite ranks and 12 unbounded rank intervals")


if __name__ == "__main__":
    check()
