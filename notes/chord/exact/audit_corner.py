"""Independent rational tests of the two truncations at reciprocal integers."""
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial
from itertools import product

from inputs import corner_pair


SCALE = 1 << 384


def log_interval(w):
    # For 1 <= w <= 3 expand log(w) in v = (w-1)/(w+1).
    # All coefficients are positive. Round both endpoints outwards.
    assert 1 <= w <= 3
    v = (w-1)/(w+1)
    assert 0 <= v <= Q(1, 2)
    a, b = int(SCALE*v), -int((-v*SCALE)//1)
    lo, hi, left, right = a, b, 0, 0
    for j in range(1, 385, 2):
        left += 2*lo//j
        right -= (-2*hi)//j
        lo = lo*a*a//(SCALE*SCALE)
        hi = -((-hi*b*b)//(SCALE*SCALE))
    # First omitted odd power has exponent 385.
    tail = Q(2*SCALE, 2**385)/(1-Q(1, 4))
    return Q(left, SCALE), (right+tail)/SCALE


def avoid(m, r):
    # Avoid all m marks when r points are sampled.
    k = (m+1)*r-1
    a, b = sorted([m, r])
    return Q(comb(k-b, a), comb(k, a))


@cache
def stirling(j, i):
    if i < 0 or i > j:
        return 0
    if not j:
        return 1
    return i*stirling(j-1, i) + stirling(j-1, i-1)


@cache
def power_mean(r, j):
    # Write powers in falling factorials before summing over the rank.
    return Q(sum(stirling(j, i)*factorial(i)*comb(r, i+1)
                 for i in range(j+1)), r**(j+1))


def independent(m, r, depth):
    x, y = Q(1, m), Q(1, r)
    L, H = -sum(y**j/(j+1) for j in range(depth+1)), 0
    for j in range(1, depth+1):
        a = power_mean(r, j)
        g = ((1-y)**(-j)-1)/y
        h = ((1-x)**(-j)-1)/x
        c = (-1)**(j+1)*a*g/j
        L += c*x**j
        H += c*h*x**(j-1)
    return L, H


def radii(n, t):
    q = Q(1, 22)
    a = 2*q**(n+1)/(1-q)
    b = 24*q**(n+1)*((n+1)/(1-q)+q/(1-q)**2)
    c = Q(1, 200)**t/(1-Q(1, 200))
    return a, b, c


def check_interval(a, b, guess, budget):
    assert guess-budget <= a <= b <= guess+budget
    return max(abs(a-guess), abs(b-guess))/budget


class Rational:
    """Intercept the exact input routine at all three error additions."""
    def __init__(self, ring, value):
        self.ring = ring
        self.v = Q(value)

    def __neg__(self):
        return self.ring(-self.v)

    def __add__(self, other):
        return self.ring(self.v+self.ring(other).v)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        return self.ring(self.v*self.ring(other).v)

    __rmul__ = __mul__

    def __truediv__(self, other):
        return self.ring(self.v/self.ring(other).v)

    def __rtruediv__(self, other):
        return self.ring(self.ring(other).v/self.v)

    def widen(self, amount):
        index = len(self.ring.seen)
        assert (self.v, amount) == self.ring.expected[index]
        self.ring.seen.append(index)
        return self.ring(self.ring.replace[index])

    def exp(self):
        assert self.v == self.ring.replace[0]
        return self.ring(self.ring.d)


class Point:
    def __init__(self, d, expected, replace):
        self.d = d
        self.expected = expected
        self.replace = replace
        self.seen = []

    def __call__(self, a):
        if isinstance(a, Rational):
            assert a.ring is self
            return a
        return Rational(self, a)


def sample(m, r):
    d, D = avoid(m, r), avoid(m-1, r)
    assert Q(1, 3) < d < D < 1
    l, u = log_interval(1/d)
    a, b = log_interval(D/d)
    assert 0 < a <= b < Q(1, 200)
    assert b*m*m < 2
    diff = (D-d)/d
    fractions = []
    for n, t in [(25, 15), (36, 24)]:
        L, H = independent(m, r, n)
        A, B, C = radii(n, t)
        fractions.append(check_interval(-u, -l, L, A))
        fractions.append(check_interval(a*m*m, b*m*m, H, B))
        # The true argument belongs to [a,b]. Bound the polynomial by
        # its endpoints and the exact divided difference by diff/[a,b].
        def series(z):
            return sum(z**i/factorial(i+1) for i in range(t))
        p, q = series(a), series(b)
        fractions.append(check_interval(diff/b-q, diff/a-p, 0, C))
        if n == 25:
            assert max(A, B, C) < Q(1, 2**90)
        else:
            # Separately test the actual code for the integer reader.
            # Inject the lower endpoint a, and the same a in diff/a,
            # to check the final formula exactly by cancellation.
            R = Point(d, [(L, A), (H, B), (p, C)], [-l, a*m*m, diff/a])
            x, y = Q(1, m), Q(1, r)
            outputs = corner_pair(R(x), R(y))
            assert R.seen == [0, 1, 2]
            small, large = d/(1-d/(r-1)), D/(1-D/(r-1))
            assert tuple(v.v for v in outputs) == (small, large, (large-small)*(m-y))
    return fractions


def corruptions():
    m, r = 24, 23
    L, H = independent(m, r, 36)
    A, B, C = radii(36, 24)
    d, D = avoid(m, r), avoid(m-1, r)
    l, u = log_interval(1/d)
    a, b = log_interval(D/d)
    cases = [
        (-u, -l, L-Q(1, 2*m), A),
        (-u, -l, independent(m, r+1, 36)[0], A),
        (a*m*m, b*m*m, H/m, B),
        (a*m*m, b*m*m, -H, B),
        (a*m*m, b*m*m, H+Q(1, 2**150), B),
        (a*m*m, b*m*m, independent(m, r, 30)[1], B),
        ((D-d)/(d*b), (D-d)/(d*a), 1+a, C),
    ]
    for i, args in enumerate(cases):
        try:
            check_interval(*args)
        except AssertionError:
            continue
        raise AssertionError(('accepted bad approximation', i))
    print("PASS", len(cases), "intentional errors rejected at m=24 and rank=23")


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    cases = list(product([24, 25, 31, 48, 101, 773], [23, 24, 25, 47, 53, 612]))
    cases.extend([(10**j, 23) for j in (3, 6, 12, 18)])
    cases.extend([(24, 10**j) for j in (3, 6, 12, 18)])
    cases.extend([(1031, 997), (2027, 2039), (4099, 4001)])
    tests = [sample(m, r) for m,r in cases]
    print("PASS", len(cases), "binomial pairs with m or rank up to 10^18")
    print("PASS", len(tests)*6, "rational log, scaled log and exponential residual checks")
    for mode, i in [("direct", 0), ("integer", 3)]:
        uppers = [max(row[j] for row in tests) for j in range(i, i+3)]
        print(mode, "maximum fractions of the three geometric budgets, rounded up to 1/10^6",
              *[-((-z*10**6)//1) for z in uppers])
    print("PASS", len(tests)*3, "integer series and", len(tests)*3, "final weight comparisons")
    corruptions()


if __name__ == "__main__":
    main()
