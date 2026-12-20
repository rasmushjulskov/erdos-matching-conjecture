"""Exact signs for CLIQUE.md. No floating-point arithmetic or external packages."""

from fractions import Fraction as Q
from math import comb, factorial
from gap import params


def lower(x, y, b, B, z):
    a, A = 1 - b, 1 - B
    return (
        (1 + x) * (1 - x * y) * A**2 * (1 - z / a)
        - a * b
        + ((1 - x * y) * A - Q(9, 100) * x) * x / (6 * (1 + x))
        + y * a * (1 - z) / 9
    )


def bernstein(values):
    """Values at j/n converted to degree-n Bernstein coefficients on [0,1]."""
    n = len(values) - 1
    monomial = [Q(0)] * (n + 1)
    for j, value in enumerate(values):
        f = [value]
        for i in range(n + 1):
            if i == j:
                continue
            g = [Q(0)] * (len(f) + 1)
            for d, c in enumerate(f):
                g[d] -= c * i / (j - i)
                g[d + 1] += c * n / (j - i)
            f = g
        monomial = [a + b for a, b in zip(monomial, f)]
    return [
        sum(c * comb(j, i) / comb(n, i) for i, c in enumerate(monomial) if i <= j)
        for j in range(n + 1)
    ]


def cleared(x, y, u):
    b = u * (1 + x / 2)
    B = u * (1 + x / (2 * (1 - x)))
    return (1 - x) ** 2 * (1 + x) * (1 - b) * lower(x, y, b, B, 1 - 2 * u)


def run():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    f = sum(Q(1, factorial(i)) for i in range(9))
    assert f > Q(1000, 368) and f + Q(10, 9 * factorial(9)) < Q(1000, 367)
    assert Q(6, 7) ** 6 < Q(2, 5)
    for m in range(4, 7):
        assert params(m, 3)[2] < Q(m - 1, m) ** (m - 1)
    for y in (Q(0), Q(1, 3)):
        l = lower(Q(1, 4), y, Q(4, 5) ** 4, Q(3, 4) ** 3, Q(266, 1000))
        assert l > 0
        print("m=4, y", y, "lower bound in millionths", int(l * 10**6))
        grid = [
            [cleared(Q(i, 30), y, Q(1101 + j, 3000)) for j in range(4)]
            for i in range(7)
        ]
        rows = list(zip(*(bernstein(row) for row in grid)))
        data = list(zip(*(bernstein(t) for t in rows)))
        if not y:
            assert not any(data[0])
            data = data[1:]
        values = [x for row in data for x in row]
        assert min(values) > 0
        print(
            "m>=5, y",
            y,
            len(values),
            "positive Bernstein coefficients, minimum in millionths",
            int(min(values) * 10**6),
        )


if __name__ == "__main__":
    run()
