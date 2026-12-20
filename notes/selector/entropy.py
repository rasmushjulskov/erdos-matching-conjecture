"""Rational bounds for the uniform gap in ENTROPY.md."""

from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial, isqrt

from gap import params


@lru_cache(None)
def D(s, r):
    # None denotes an infinite endpoint.
    if s is None:
        return Q(r - 1, r) ** r if r else Q(3678794, 10**7)
    if r is None:
        return Q(s - 1, s) ** (s - 1)
    return Q(comb(s * (r - 1), r), comb(s * r - 1, r))


def F(s, r):
    if r is None:
        return D(s, r)
    return Q(r, r - 1) * D(s, r)


def root(u):
    return Q(isqrt((u * 10**12).__floor__()) + 1, 10**6)


def log_bound(t):
    # for t>1. atanh series after dividing by powers of 2
    assert t >= 1
    n = 0
    while t > 2:
        t /= 2
        n += 1
    z = (t - 1) / (t + 1)
    return n * Q(693148, 10**6) + 2 * z * (
        1 + z * z / 3 + z**4 / 5 + z**6 / 7 + z**8 / 9 + z**10 / (11 * (1 - z * z))
    )


def bnds(m, M, r, R, w):
    # [m,M] x [r,R]
    K = M + 1 if M else None
    T = R - 1 if R else None
    x = Q(1, m)
    x0 = Q(1, M) if M else Q(0)
    y = Q(1, r)
    y0 = Q(1, R) if R else Q(0)
    e0, e = F(K, R), F(m + 1, r)
    f0, f = F(M, R), F(m, r)
    d, t0, t = D(K, r - 1), F(K, T), F(m + 1, r - 1)
    # upper and lower bounds on xi, etc.
    xi = 1 + y / (1 - y) * (1 - f0)
    xi0 = 1 + y0 / (1 - y0) * (1 - f)
    Z = f * x / (2 * (1 - x))
    eta = 1 - x * (Z + e * (xi - 1)) / ((1 - e) * (1 - x * xi))
    nu = f * (1 + x * (xi - 1) / (1 - x * xi))
    om = 1 - y * (1 + x)
    om1 = 1 - y0 * (1 + x0)
    mx = (1 + x) * (1 - t0) * max((1 - d) * (1 - y0) / (d * (1 - e)), 1 / e0)
    rv = max((1 - e0) / (1 - t), nu * om1 / t0)
    cap = max(rv * mx / eta, rv * mx + nu * (1 - om))
    c = 2 * (cap + 2) / 3
    assert 0 < om <= 1 and 0 < eta <= 1 and 0 < 1 - x * xi
    # logarithms and square root
    B0 = f0 * (1 - y) / (1 - y * f0)
    B1 = f * (1 - y0) / (1 - y0 * f)
    H = 1 / B0 - 1 + x * xi
    H0 = 1 / B1 - 1 + x0 * xi0
    J = 1 + x * f / (1 - e)
    p = x / om
    C0 = (f + Z + (1 - f0) / (1 - y)) / (1 - e)
    C1 = (1 - x0 * xi0) / om * (1 + p) * c
    C2 = J * (1 + p)
    C3 = J * (1 + x) / om
    # The odd harmonics of degree at least three can also be negative.
    C4 = p * root(H * J / eta) + x**2 / om**3
    assert J * w * 3 < H0 and H0 >= 1 and w < Q(1, 3)
    v = (
        w
        * (
            C0
            + C1 * log_bound(1 / w)
            + C2 * log_bound(1 / (eta * w))
            + C3 * log_bound(H / w)
        )
        + C4
    )
    assert isinstance(xi0-v,Q)
    return xi0 - v


def boxes(ms, rs, w):
    rows = []
    for m, m1 in zip(ms, ms[1:]):
        for r, r1 in zip(rs, rs[1:]):
            rows.append(
                (bnds(m, m1 - 1 if m1 else None, r, r1 - 1 if r1 else None, w), m, r)
            )
    v, m, r = min(rows)
    print(
        "w",
        w,
        "m >=",
        ms[0],
        "r >=",
        rs[0],
        "rectangles",
        len(rows),
        "min slack x 10^6 >",
        int(v * 10**6),
        "near",
        m,
        r,
    )
    assert v > 0


def small(m, t, w, last=False):
    d, f, b = params(m, t)
    E = params(m + 1, t + 1)[1]
    d1, f1, b0, b1, E0, E1, y0, y1 = d, f, b, b, E, E, Q(1, t), Q(1, t)
    if last:
        assert t >= 7
        b0, d1 = d, D(m, None)
        b1, E0, y0 = d1, D(m + 1, None), Q(0)
    M = max(1, (1 - E0) / (1 - b1))
    v0 = (1 - b0) * m / ((1 - E1) * (1 + y0))
    v1 = b1 * (m + y1) / E0
    C = max(v0 * d1, v1 * f1)
    J = max(v0 * max(d1 * d1, Q(1, m)), v1 * max(f1 * f1, Q(1, m)))
    a, o = 1 + Q(1, 2 * m), Q(3, 4 * m)
    z = b0 - a * w * C
    p = J - w * C * C
    assert min(z, z * z - o * o * M * p, a * a * p - o * o * M * C * C) > 0, (
        m,
        t,
        w,
        z,
        p,
    )


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    s = sum((Q(1, factorial(i)) for i in range(13)), Q(0))
    assert Q(3678794, 10**7) * (s + Q(2, factorial(13))) < 1
    assert log_bound(Q(2)) < Q(693148, 10**6)
    for m in range(4, 15):
        for t in range(2, 8):
            small(m, t, Q(1, 25) if t < 4 else Q(1, 20), t == 7)
    print("PASS 66 small parameter regions")
    boxes(
        [15, 17, 20, 25, 32, 49, None],
        [3, 4, 5, 6, 8, 11, 17, 30, None],
        Q(1, 25),
    )
    boxes(
        [15, 16, 17, 19, 21, 24, 28, 34, 41, 52, 80, None],
        [5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 19, 23, 29, 38, 53, 80, None],
        Q(1, 20),
    )
    boxes(
        [24, 28, 34, 41, 52, 80, None],
        [6, 7, 8, 9, 10, 12, 15, 20, 28, 44, 80, None],
        Q(1, 18),
    )
    boxes([64, 80, 110, None], [12, 16, 23, 35, 60, None], Q(1, 16))


if __name__ == "__main__":
    main()
