"""Small rational sign checks in the uniform exterior gap proof."""

from fractions import Fraction as Q
from math import comb


def params(m, t):
    D = Q(comb(m * (t - 1), t), comb(m * t - 1, t))
    F = D * Q(t, t - 1)
    return D, F, D / (1 + D - F)


def signs(m, t, tail=False):
    d, f, b = params(m, t)
    E = params(m + 1, t + 1)[1]
    if tail:
        assert t >= 7
        D1 = Q(m - 1, m) ** (m - 1)
        F1 = f
        B0, B1 = d, D1
        E0, E1 = Q(m, m + 1) ** m, E
        y0, y1 = Q(0), Q(1, t)
    else:
        D1, F1 = d, f
        B0 = B1 = b
        E0 = E1 = E
        y0 = y1 = Q(1, t)
    M = max(1, (1 - E0) / (1 - B1))
    v0 = M * (1 - B0) * m / ((1 - E1) * (1 + y0))
    v1 = M * B1 * (m + y1) / E0
    C = max(v0 * D1, v1 * F1)
    J = max(v0 * max(D1**2, Q(1, m)), v1 * max(F1**2, Q(1, m)))
    a = 1 + Q(1, 2 * m)
    o = Q(3, 4 * m)
    e = Q(1, 2 * (m + 1))
    gap = B0 - a * e * C
    residual = J - e * C * C
    return gap, gap**2 - o**2 * residual, a**2 * residual - o**2 * C**2


def run():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    for t in range(2, 7):
        assert params(4, t)[2] < Q(1, 2)
        assert params(10, t)[2] < Q(39, 100)
    assert Q(9, 10) ** 9 < Q(39, 100)
    for m in range(4, 16):
        data = [signs(m, t, t == 7) for t in range(2, 8)]
        margins = [min(v) for v in zip(*data)]
        assert min(margins) > 0
        print(
            "m",
            m,
            "positive sign margins in millionths",
            [int(v * 10**6) for v in margins],
        )
    assert (1 - Q(9, 14)) ** 2 > Q(3, 4) ** 2 * Q(36, 49) * Q(3, 10)
    print("PASS 72 rational parameter regions and the final large-m sign")


if __name__ == "__main__":
    run()
