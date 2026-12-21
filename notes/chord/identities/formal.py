"""Sparse polynomials over Q(m,r,b,B,bt,Bt).

A scalar is a fraction of integer polynomials, with exact cancellation.
A term of a moment polynomial is indexed by a sorted tuple of named
variables. Variables beginning with '@' are local random quantities to be
integrated out. The rest are the moments in the certificate.
"""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations_with_replacement
from math import prod

from regular import CTX, guard

UNIT = CTX.constant(1)
NIL = CTX.constant(0)


def divide(a, g):
    q = a // g
    assert q * g == a
    return q


class R:
    __slots__ = ("num", "den")

    def __init__(self, value=0, den=None):
        if den is None:
            if isinstance(value, R):
                self.num, self.den = value.num, value.den
                return
            assert isinstance(value, (Q, int))
            self.num = CTX.constant(value.numerator)
            self.den = CTX.constant(value.denominator)
            return
        assert den
        if not value:
            self.num, self.den = NIL, UNIT
            return
        if not den.is_one():
            g = value.gcd(den)
            if not g.is_one():
                value, den = divide(value, g), divide(den, g)
            if den.leading_coefficient() < 0:
                value, den = -value, -den
        self.num, self.den = value, den

    def __bool__(self):
        return bool(self.num)

    def __eq__(self, other):
        if isinstance(other, P):
            return NotImplemented
        t = rat(other)
        return self.num * t.den == t.num * self.den

    def __repr__(self):
        return str(self.num) if self.den.is_one() else f"({self.num})/({self.den})"

    def __neg__(self):
        return R(-self.num, self.den)

    def __add__(self, other):
        if isinstance(other, P):
            return NotImplemented
        t = rat(other)
        if not self or not t:
            return self if self else t
        if self.den == t.den:
            return R(self.num + t.num, self.den)
        return R(self.num * t.den + t.num * self.den, self.den * t.den)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        if isinstance(other, P):
            return NotImplemented
        t = rat(other)
        if not self or not t:
            return ZERO
        if self.num.is_one() and self.den.is_one():
            return t
        if t.num.is_one() and t.den.is_one():
            return self
        return R(self.num * t.num, self.den * t.den)

    __rmul__ = __mul__

    def __truediv__(self, other):
        t = rat(other)
        guard(t.num)
        return R(self.num * t.den, self.den * t.num)

    def __rtruediv__(self, other):
        return rat(other) / self

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 0
        return R(self.num**n, self.den**n)


@lru_cache(maxsize=2048)
def constant(x):
    return R(x)


def rat(z):
    return z if isinstance(z, R) else constant(z)


ZERO = rat(0)
ONE = rat(1)
m, r, b, B, bt, Bt = (R(v, UNIT) for v in CTX.gens())


class P:
    __slots__ = ("data",)

    def __init__(self, value=0):
        if isinstance(value, P):
            self.data = value.data
        elif isinstance(value, dict):
            self.data = {u: rat(c) for u, c in value.items() if c}
        else:
            self.data = {(): rat(value)} if value else {}

    def __repr__(self):
        return repr(self.data)

    def __eq__(self, other):
        return self.data == pol(other).data

    def __bool__(self):
        return bool(self.data)

    def __add__(self, other):
        data = self.data.copy()
        for u, w in pol(other).data.items():
            data[u] = data.get(u, ZERO) + w
        return P(data)

    __radd__ = __add__

    def __neg__(self):
        return P({u: -c for u, c in self.data.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        if not isinstance(other, P):
            return P({u: c * other for u, c in self.data.items()})
        data = {}
        for u, c in self.data.items():
            for v, w in other.data.items():
                key = tuple(sorted(u + v))
                data[key] = data.get(key, ZERO) + c * w
        return P(data)

    __rmul__ = __mul__

    def __truediv__(self, other):
        return self * (ONE / other)

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 0
        return prod([self] * n, start=P(1))

    def apply(self, rule):
        """Integrate all local factors as one product, leaving the rest untouched."""
        answer = P()
        for mon, c in self.data.items():
            local = tuple(t for t in mon if t[0].startswith("@"))
            fixed = tuple(t for t in mon if not t[0].startswith("@"))
            answer += P({fixed: c}) * rule(local)
        return answer


def pol(z):
    return z if isinstance(z, P) else P(z)


def atom(*key):
    return P({(key,): ONE})


def local(tag, *args):
    return atom("@" + tag, *args)


def basis(d):
    return sorted(
        p
        for j in range(d + 1)
        for p in combinations_with_replacement(range(1, d + 1), j)
        if sum(p) <= d
    )


def falling(z, j):
    return prod((z - a for a in range(j)), start=ONE)
