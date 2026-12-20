"""Small rational inequalities for FIRST.md."""

from fractions import Fraction as Q
from math import factorial


def q(s):
    return Q(str(s))


def replay():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert sum(Q(2, 3) ** i / factorial(i) for i in range(6)) * Q(70, 136) > 1
    assert (1 - Q(2, 12)) ** 4 < Q(27, 55)
    assert (1 - Q(2, 15)) ** 5 < Q(46, 91)
    v = q(".001")
    assert (1 - Q(27, 64)) * (1 - Q(1, 12)) / (6 * Q(5, 4)) > q(".070")
    assert (1 - Q(27, 64)) ** 2 * q(".396") > q(".13")
    assert Q(27, 64) ** 2 / q(".0075") * v < q(".024")
    assert Q(27, 64) ** 2 / q(".11") * v < q(".0017")
    # x < .024, e < .0017, y < .0068
    for x, B in [(q(".024"), q(".373")), (q(".002"), q(".369"))]:
        assert q(".368") * (1 + x / (2 * (1 - x))) < B
        c = (1 - B) * (1 - x / 3) / (6 * (1 + x)) - x / 4
        d = (1 - B) ** 2 * q(".9983") - x / 6
        if x == q(".024"):
            assert B * B < 2 * c
        else:
            assert B * B < q("1.5") * c
            assert B * B < q(".4") * d
    # x <= 1.5v, e <= .4v, y <= 1.6v
    x = q("1.5") * v
    B = q(".369")
    F = q("1.002")
    assert 1 + x / (1 - x / 3) < F
    assert (1 - B) * (1 - q(".4") * v) > q(".630")
    assert F * B / q(".367") < q("1.01")
    assert F * (Q(2, 3) - (1 - B) * q(".630")) * 3 < 1
    w = B + 3 * q("1.5") ** 2 * v / 4
    assert w < q(".371")
    assert w / (1 - B) < q(".60")
    assert 1 + v * (q(".6") ** 2 + 9 * q("1.5") ** 2 / 4) < q("1.006")
    assert 1 + q("1.5") ** 2 * v / 4 < q("1.001") ** 2
    assert (1 - x * q(".0016")) * q(".630") - 2 * x * q("1.001") > q(".626")
    assert F * q("1.01") ** 2 + 3 * F**2 * v < q("1.03")
    assert q(".626") ** 4 > q(".371") ** 2 * q("1.006") * q("1.03")
    print(
        "PASS scalar estimates for the first projection including the strict fourth-power comparison"
    )


if __name__ == "__main__":
    replay()
