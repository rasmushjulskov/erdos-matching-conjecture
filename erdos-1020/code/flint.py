"""Standard-library implementations of the two integer classes used in layers/.

Use PYTHONPATH=plain python3 -S layers/verify.py . to select this file.
"""

from functools import lru_cache
from itertools import chain, zip_longest
from math import sumprod


@lru_cache(1024)
def offset(w, n):
    """Integer with n base-256**w digits, all equal to half the base."""
    return ((1 << (8 * w * n)) - 1) // ((1 << (8 * w)) - 1) << (8 * w - 1)


def multiply(a, b):
    """Return all coefficients of a*b in order of increasing degree."""
    if not a or not b:
        return []
    if len(a) < len(b):
        a, b = b, a
    if len(b) == 1:
        return [v * b[0] for v in a]
    n = len(a) + len(b) - 1
    if len(a) * len(b) < 400:
        rev = b[::-1]
        return [
            sumprod(
                a[max(0, i - len(b) + 1) : i + 1], rev[max(0, len(b) - 1 - i) : n - i]
            )
            for i in range(n)
        ]
    # Evaluate at the base B. Every input and product coefficient has
    # absolute value at most M, strictly below B/2. Adding offset lets
    # us unpack the result without carries, even for signed coefficients.
    M = (1 + sum(map(abs, a))) * (1 + sum(map(abs, b)))
    w = (M.bit_length() + 8) // 8
    half = 1 << (8 * w - 1)
    assert M < half

    def pack(poly):
        data = b"".join((x + half).to_bytes(w, "little") for x in poly)
        return int.from_bytes(data, "little") - offset(w, len(poly))

    data = (pack(a) * pack(b) + offset(w, n)).to_bytes(w * n, "little")
    return [
        int.from_bytes(data[i : i + w], "little") - half for i in range(0, w * n, w)
    ]


class fmpz_poly:
    def __init__(self, values=()):
        a = self.a = list(values)
        while a and not a[-1]:
            a.pop()

    def __getitem__(self, i):
        assert i >= 0
        return self.a[i] if i < len(self.a) else 0

    def __setitem__(self, i, v):
        assert i >= 0 and type(v) is int
        self.a.extend([0] * (i + 1 - len(self.a)))
        self.a[i] = v
        while self.a and not self.a[-1]:
            self.a.pop()

    def __iter__(self):
        return iter(self.a)

    def coeffs(self):
        return self.a

    def degree(self):
        return len(self.a) - 1

    def length(self):
        return len(self.a)

    def right_shift(self, n):
        return fmpz_poly(self.a[n:])

    def truncate(self, n):
        return fmpz_poly(self.a[:n])

    def __floordiv__(self, n):
        # Reproduce FLINT's constant-polynomial quotient. A coefficient
        # of magnitude below n is left in the remainder. Either rounding
        # has absolute error less than one, as required by Ring.trim.
        assert n > 0
        return fmpz_poly(x // n if abs(x) >= n else 0 for x in self.a)

    def __add__(self, other):
        return fmpz_poly(a + b for a, b in zip_longest(self.a, other.a, fillvalue=0))

    def __mul__(self, other):
        b = [other] if type(other) is int else other.a
        return fmpz_poly(multiply(self.a, b))

    def __neg__(self):
        return self * -1

    def __sub__(self, other):
        return self + (fmpz_poly([-other]) if type(other) is int else other * -1)

    @classmethod
    def chebyshev_t(cls, j):
        a, b = cls([1]), cls([0, 1])
        for _ in range(j):
            a, b = b, cls([0, 2]) * b - a
        return a


class fmpz_mat:
    def __init__(self, m, n, data=None):
        if data is None:
            data = [0] * (m * n)
        assert m > 0 and n > 0 and len(data) == m * n
        self.rows = [data[i : i + n] for i in range(0, m * n, n)]

    def __getitem__(self, ij):
        i, j = ij
        return self.rows[i][j]

    def __setitem__(self, ij, v):
        i, j = ij
        self.rows[i][j] = v

    def ncols(self):
        return len(self.rows[0])

    def entries(self):
        return list(chain.from_iterable(self.rows))

    def tolist(self):
        return self.rows

    def transpose(self):
        return fmpz_mat(
            self.ncols(), len(self.rows), list(chain.from_iterable(zip(*self.rows)))
        )

    def __mul__(self, other):
        cols = list(zip(*other.rows))
        return fmpz_mat(
            len(self.rows), len(cols), [sumprod(a, b) for a in self.rows for b in cols]
        )
