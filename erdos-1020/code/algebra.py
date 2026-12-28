"""Sparse polynomials with coefficients depending on five numerical inputs.

A polynomial is a sum of named monomials. Each monomial is a sorted tuple
of factors. For the separation test we allow a separate unknown for every
nonconstant monomial. Sharing numerical expressions saves repeated Taylor
arithmetic. No solver or floating point operations are needed here.
"""

from fractions import Fraction as Q
from functools import cache
from math import prod


def join(*words):
    return tuple(sorted(i for w in words for i in w if i))


def name(s):
    assert all(1 <= i <= 9 for i in s)
    return "".join(map(str, s))


class Sum(dict):
    def __init__(self, value=0):
        if isinstance(value, dict):
            super().__init__(value)
        elif value:
            super().__init__({(): value})
        else:
            super().__init__()

    def __add__(a, b):
        p = Sum(a)
        for k, v in Sum(b).items():
            p[k] = p.get(k, 0) + v
        return p

    __radd__ = __add__

    def __neg__(a):
        return Sum({k: -v for k, v in a.items()})

    def __sub__(a, b):
        return a + (-b)

    def __rsub__(a, b):
        return -a + b

    def __mul__(a, b):
        if not isinstance(b, dict):
            return Sum({k: v * b for k, v in a.items()}) if b else Sum()
        p = Sum()
        for i, u in a.items():
            for j, v in b.items():
                k = tuple(sorted(i + j))
                p[k] = p.get(k, 0) + u * v
        return p

    __rmul__ = __mul__

    def __truediv__(a, b):
        return a * (Q(1) / b)

    def __pow__(a, n):
        assert isinstance(n, int) and n >= 0
        return prod([a] * n, start=Sum(1))


def unknown(key):
    return Sum({(key,): 1})


def gram(base, entry):
    return [[Sum(entry(i, j)) for j in base] for i in base]


class Param:
    """One numerical expression, interned by operation and operands."""

    def __init__(self, op, left, right=None):
        self.op, self.left, self.right = op, left, right

    @staticmethod
    @cache
    def make(op, x, y=None):
        return Param(op, x, y)

    def __add__(a, b):
        if isinstance(b, Sum):
            return NotImplemented
        return Param.make("+", a, b) if b else a

    __radd__ = __add__

    def __mul__(a, b):
        if isinstance(b, Sum):
            return NotImplemented
        if b == 1:
            return a
        return Param.make("*", a, b) if b else 0

    __rmul__ = __mul__

    def __neg__(a):
        return a * -1

    def __sub__(a, b):
        return a + (-b)

    def __rsub__(a, b):
        return -a + b

    def __truediv__(a, b):
        return Param.make("/", a, b)

    def __rtruediv__(a, b):
        return Param.make("/", b, a)

    def __pow__(a, n):
        assert isinstance(n, int) and n >= 0
        return prod([a] * n)


class System:
    """Store the upper triangle of each square test in column order."""

    def __init__(self, matrices):
        self.graph = []

        @cache
        def number(z):
            if isinstance(z, Param):
                a, b = z.left, z.right
                node = (
                    (z.op, a, None) if z.op == "input" else (z.op, number(a), number(b))
                )
            else:
                assert isinstance(z, (Q, int)), (type(z), repr(z)[:170])
                node = ("constant", Q(z), None)
            self.graph.append(node)
            return len(self.graph) - 1

        self.names = sorted(
            {k for m in matrices.values() for row in m for p in row for k in p},
            key=lambda k: (len(k), k),
        )
        assert self.names[0] == ()
        index = {x: i for i, x in enumerate(self.names)}
        self.blocks = []
        self.layout = ([], [], [])
        rows, cols, values = self.layout
        pos = 0
        for key, M in matrices.items():
            self.blocks.append((key, len(M), pos))
            for j in range(len(M)):
                for i in range(j + 1):
                    for mon, value in M[i][j].items():
                        if value:
                            rows.append(pos)
                            cols.append(index[mon])
                            values.append(number(value))
                    pos += 1
        self.shape = (pos, len(index))
        number.cache_clear()
        Param.make.cache_clear()

    def eval(self, inputs, convert):
        v = []
        for op, a, b in self.graph:
            if op == "input":
                z = inputs[a]
            elif op == "constant":
                z = convert(a)
            elif op == "+":
                z = v[a] + v[b]
            elif op == "*":
                z = v[a] * v[b]
            else:
                assert op == "/"
                z = v[a] / v[b]
            v.append(z)
        return v


@cache
def split(word):
    """Distinguish positions, so repeated letters give multiplicities."""
    return tuple(
        (
            tuple(v for i, v in enumerate(word) if mask >> i & 1),
            tuple(v for i, v in enumerate(word) if not (mask >> i & 1)),
        )
        for mask in range(1 << len(word))
    )


@cache
def partitions(w):
    if not w:
        return ((),)
    return tuple(((w[0],) + a,) + p for a, b in split(w[1:]) for p in partitions(b))


@cache
def sample(w):
    """Group coincidences, then invert to remove distinctness."""
    from math import factorial

    z = {}
    for p in partitions(w):
        j = len(p)
        for q in partitions(tuple(map(sum, p))):
            h = tuple(sorted(map(sum, q)))
            u = prod((-1) ** (len(b) - 1) * factorial(len(b) - 1) for b in q)
            z[j, h] = z.get((j, h), 0) + u
    return tuple((j, h, u) for (j, h), u in z.items() if u)
