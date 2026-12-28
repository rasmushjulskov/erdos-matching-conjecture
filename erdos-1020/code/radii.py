"""Absolute bounds for the unknown monomials, independent of the two reciprocal coordinates."""

from functools import cache
from fractions import Fraction as Q
from math import comb, isqrt, prod


def root(q):
    a = isqrt(int(q))
    return a + int(a * a < q)


def bell(powers):
    # Recurrence on the part containing a specified position.
    ans = [1]
    for j in range(1, 11):
        ans.append(
            sum(comb(j - 1, i - 1) * ans[j - i] * powers(i) for i in range(1, j + 1))
        )
    return ans


def radii(system):
    cap = system.cap
    V = Q(7, 4)
    one = bell(lambda i: 1 if i == 1 else V * cap ** (i - 2))
    two = bell(lambda i: V * cap ** (2 * i - 2))
    for j in range(1, 10, 2):
        one[j] = root(one[j - 1] * one[j + 1])

    def moment(word, power=1):
        a = word.count("1") * power
        n = len(word) * power
        if n == 0:
            return Q(1)
        cost = power * sum(max(0, int(j) - 2) for j in word)
        return cap**cost * (a * one[n] + (n - a) * two[n]) * Q(1, n)

    def norm(word):
        return root(moment(word, 2))

    @cache
    def bound(key):
        if key == "de":
            return system.u_max
        if key in ("zp", "zg"):
            return Q(1, 4)
        head, tail = key[0], key[1:]
        if head == "w":
            return V * cap ** (int(tail) - 2)
        if head in "PH":
            return moment(tail)
        if head in "BG":
            return prod(norm(w[1:]) for w in tail.split("_"))
        if head == "r":
            if "i" in tail:
                word, j = tail[1:].split("i")
                return cap ** (int(j) - 1) * (
                    3 * norm(word) + (norm(word + "1") if j == "1" else 0)
                )
            return Q(norm(tail[1:]), 2)
        raise ValueError(key)

    return [prod(map(bound, w)) for w in system.names]
