"""Integer enclosures on a unit interval or square.

A pair (a,e) means that the target is uniformly within e/SCALE of
the polynomial with integer coefficients a and denominator SCALE.
No smoothness is assumed. The proof uses the triangle inequality and
a reciprocal check by multiplying back.
"""
from fractions import Fraction as Q
from math import factorial


BITS = 192
SCALE = 1 << BITS
LAST = 60


def ceil_ratio(a, b):
    assert b > 0
    return -((-a) // b)


def powers(dim, degree):
    assert dim in (1, 2) and degree >= 0
    if dim == 1:
        return [(n, 0) for n in range(degree + 1)]
    return [(n-j, j) for n in range(degree + 1) for j in range(n + 1)]


class Ring:
    def __init__(self, dim, degree):
        self.dim = dim
        self.degree = degree
        self.powers = powers(dim, degree)
        self.n = len(self.powers)
        self.constants = {}
        extended = powers(dim, 2 * degree)
        index = {ij: i for i, ij in enumerate(extended)}
        self.full = len(index)
        self.products = [[index[i+u,j+v] for u,v in self.powers] for i,j in self.powers]
        # To suggest the inverse coefficient at p, only use terms from
        # nonconstant coefficients of the divisor and earlier inverse terms.
        self.recurrence = [[] for _ in self.powers]
        for i in range(1, self.n):
            for j, k in enumerate(self.products[i]):
                if k < self.n:
                    assert j < k
                    self.recurrence[k].append((i, j))

    def constant(self, q):
        assert isinstance(q, (Q, int))
        if q not in self.constants:
            z, rem = divmod(q.numerator * SCALE, q.denominator)
            self.constants[q] = Enclosure(self, [z] + [0]*(self.n - 1), int(rem != 0))
        return self.constants[q]

    def __call__(self, a):
        if isinstance(a, Enclosure):
            assert a.ring is self
            return a
        return self.constant(a)

    def variable(self, axis, centre, radius):
        assert 0 <= axis < self.dim and self.degree >= 1
        direction = [0]*self.n
        direction[axis+1] = SCALE
        return self(centre) + Enclosure(self, direction, 0) * self(radius)


class Enclosure:
    __slots__ = ("ring", "a", "error", "size")

    def __init__(self, ring, a, error):
        assert len(a) == ring.n and error >= 0
        self.ring, self.a, self.error = ring, a, error
        self.size = sum(map(abs, a))

    def upper(self):
        return Q(2*min(self.a[0], 0) + self.size + self.error, SCALE)

    def widen(self, amount):
        assert isinstance(amount, Q) and amount >= 0
        extra = ceil_ratio(amount.numerator * SCALE, amount.denominator)
        return Enclosure(self.ring, self.a, self.error + extra)

    def __neg__(self):
        return Enclosure(self.ring, [-t for t in self.a], self.error)

    def __add__(self, b):
        b = self.ring(b)
        return Enclosure(self.ring, [x+y for x,y in zip(self.a,b.a)], self.error+b.error)

    __radd__ = __add__

    def __sub__(self, b):
        b = self.ring(b)
        return Enclosure(self.ring, [x-y for x,y in zip(self.a,b.a)], self.error+b.error)

    def __rsub__(self, b):
        return self.ring(b) - self

    def __mul__(self, b):
        R = self.ring
        b = R(b)
        # Exact full convolution, followed by truncation and rounding.
        result = [0]*R.full
        for coef, row in zip(self.a, R.products):
            if coef:
                for v, j in zip(b.a, row):
                    if v:
                        result[j] += coef*v
        err = self.error*(b.size+b.error) + self.size*b.error
        err += sum(map(abs, result[R.n:]))
        w = [z >> BITS for z in result[:R.n]]
        err += sum(result[i] - (c << BITS) for i, c in enumerate(w))
        return Enclosure(R, w, ceil_ratio(err, SCALE))

    __rmul__ = __mul__

    def inverse(self):
        R, a = self.ring, self.a
        lower = 2*abs(a[0]) - self.size - self.error
        if lower <= 0:
            raise ArithmeticError("divisor might vanish")
        # Only the residual test below is needed for correctness.
        v = [(SCALE * SCALE) // a[0]]
        for row in R.recurrence[1:]:
            v.append((-sum(a[i]*v[j] for i, j in row)) // a[0])
        b = Enclosure(R, v, 0)
        defect = 1 - self*b
        err = ceil_ratio((defect.size + defect.error)*SCALE, lower)
        return Enclosure(R, v, err)

    def __truediv__(self, b):
        if isinstance(b, int):
            assert b > 0
            return Enclosure(self.ring, [z//b for z in self.a],
                             ceil_ratio(self.error + sum(z % b for z in self.a), b))
        return self*self.ring(b).inverse()

    def __rtruediv__(self, b):
        return self.inverse()*b

    def exp(self):
        assert self.size + self.error <= 2*SCALE
        # Taylor's series with absolute argument at most 2. Bound all
        # terms after LAST by a geometric series starting at LAST+1.
        tail = Q(2**(LAST+1), factorial(LAST+1)) / (1 - Q(2, LAST+2))
        value = self.ring(1)
        for j in range(LAST, 0, -1):
            value = 1 + (value*self)/j
        return value.widen(tail)
