"""Finite slice expectations without enumeration.

A tuple p denotes the product of P_i for i in p. Here P_i is the
sum of the i-th powers of the labels in the random set. A polynomial
in a sample and its ground set is keyed by (ground, sample).
"""
from collections import Counter
from functools import cache, cached_property
from itertools import product
from math import factorial, prod

from algebra import join


def memo(method):
    return cached_property(lambda self: cache(method.__get__(self)))


def split(p):
    for bits in range(1 << len(p)):
        u = tuple(e for i, e in enumerate(p) if bits >> i & 1)
        v = tuple(e for i, e in enumerate(p) if not bits >> i & 1)
        yield u, v


def arrays(d, first=1):
    return ((),) + tuple((i,) + r for i in range(first, d+1)
                         for r in arrays(d-i, i))


@cache
def partitions(p):
    if not p:
        return ((),)
    out = []
    for blocks in partitions(p[1:]):
        out.append(((p[0],),) + blocks)
        for i, b in enumerate(blocks):
            out.append(blocks[:i] + ((p[0],) + b,) + blocks[i+1:])
    return tuple(out)


@cache
def collect(p):
    pairs = ((tuple(sorted(map(sum, blocks))), tuple(sorted(map(len, blocks))))
             for blocks in partitions(p))
    return tuple(Counter(pairs).items())


@cache
def mobius(n):
    cnt = Counter(map(len, partitions((1,)*n)))
    return tuple((j, (-1)**(j-1)*factorial(j-1)*mult) for j, mult in cnt.items())


@cache
def weights(sizes):
    out = Counter()
    for item in product(*map(mobius, sizes)):
        out[sum(j for j, c in item)] += prod(c for j, c in item)
    return tuple(out.items())


class Slices:
    def __init__(self, x, y):
        # n = N x / r, s0 = s / x. Neither degenerates for x -> 0.
        self.x, self.y = x, y
        self.n = 1 + x*(1-y)
        self.s0 = (self.n-x)/(self.n*(self.n-x*y))

    @memo
    def coefficient(self, size, population, pattern, groups):
        """Expected coefficient divided by x^groups.

        size is the sample size divided by r. population is the
        population size multiplied by x/r. groups cannot exceed the
        number of distinct sampled locations.
        """
        x, y = self.x, self.y
        prob = [1]
        for j in range(sum(pattern)):
            prob.append(prob[-1]*(size-j*y)/(population-j*x*y))
        return sum(c*x**(j-groups)*prob[j] for j, c in weights(pattern))

    @memo
    def mean(self, p, layer):
        out = Counter()
        for (ground, pattern), count in collect(p):
            if 1 in ground:
                continue
            h = len(ground)
            coef = self.coefficient(1-layer*self.y, self.n, pattern, h)
            out[ground, ()] += count*coef/self.s0**h
        return out

    @memo
    def delete(self, p):
        out = Counter({((), p): 1})
        for u, v in split(p):
            if v:
                out[(), join(u, (sum(v),))] += (-1)**len(v)*self.y
        return out

    @memo
    def insert(self, p):
        out = Counter({((), p): 1})
        for u, v in split(p):
            if not v:
                continue
            j = sum(v)
            if j != 1:
                out[(j,), u] += self.y/self.s0
            out[(), join(u, (j,))] -= self.y*self.x
        return out

    @memo
    def disjoint(self, p):
        """Nonconstant terms of the disjoint expectation divided by rho.

        The omitted constant terms cancel when paired with a centred
        function. At least one local power sum remains in every term.
        """
        out = Counter()
        x, y = self.x, self.y
        for (ground, pattern), count in collect(p):
            for u, v in split(ground):
                if not v or 1 in u:
                    continue
                coef = self.coefficient(1, self.n-x, pattern, len(u)+1)
                out[u, v] += count*(-1)**len(v)*(1-x*y)*coef/self.s0**len(u)
        return out
