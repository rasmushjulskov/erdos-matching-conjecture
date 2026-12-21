"""Integer comparison of two expansions of finite population moments.

No population size, row size, or label vector is substituted. A key (j,p)
multiplies (s)_j/(N)_j and a product of the population power sums indexed
by p. Lists correspond to SampleCollision.lean and SampleLaw.lean.
"""
from collections import Counter
from functools import cache
from fractions import Fraction as Q
from itertools import combinations
from math import comb, prod

import sampling


def merge(a, p):
    if not p:
        return ()
    b, tail = p[0], p[1:]
    return ((a+b,)+tail,)+tuple((b,)+q for q in merge(a, tail))


@cache
def occupy(p):
    if not p:
        return ((),)
    a, tail = p[0], p[1:]
    return tuple(z for q in occupy(tail) for z in (((a,)+q,)+merge(a, q)))


@cache
def inject(p):
    if not p:
        return {(): 1}
    a, tail = p[0], p[1:]
    answer = Counter()
    for q, w in inject(tail).items():
        answer[tuple(sorted((a,)+q))] += w
    for z in merge(a, tail):
        assert len(z) == len(tail)
        for q, w in inject(z).items():
            answer[q] -= w
    return answer


def recursive(p):
    result = Counter()
    for q in occupy(p):
        for z, w in inject(q).items():
            result[len(q), z] += w
    return {k: v for k, v in result.items() if v}


def partition(p):
    result = Counter()
    for (q, sizes), count in sampling.collect(p):
        for j, w in sampling.weights(sizes):
            result[j, q] += count*w
    return {k: v for k, v in result.items() if v}


def compositions(n):
    if not n:
        yield ()
    for i in range(1, n+1):
        for p in compositions(n-i):
            yield (i,)+p


def literal(population, size, coeffs):
    # Direct subset enumeration. Integer sums before the two divisions.
    N = len(population)
    def values(S):
        return [sum(c**d for c in S) for d in range(9)]
    P = values(population)
    draws = [values(S) for S in combinations(population, size)]
    for p, terms in coeffs.items():
        lhs = Q(sum(prod(x[i] for i in p) for x in draws), len(draws))
        rhs = sum(Q(comb(size, j), comb(N, j))*w*prod(P[i] for i in q)
                  for (j, q), w in terms.items() if j <= size)
        assert lhs == rhs, (population, size, p, lhs, rhs)
    return len(coeffs)


def run():
    coeffs = {}
    total = 0
    for n in range(9):
        for p in compositions(n):
            a, b = recursive(p), partition(p)
            assert a == b, (p, a, b)
            assert a == coeffs.setdefault(tuple(sorted(p)), a)
            total += len(a)
    assert len(occupy((1,)*8)) == 4140
    print("PASS 256 exponent lists, 67 multisets, degree 0 through 8,",
          total, "nonzero coefficients")
    assert len(coeffs) == 67
    count = 0
    for N in range(1, 13):
        for s in range(N+1):
            count += literal([i*i-3*i-8 for i in range(N)], s, coeffs)
    print("PASS", count, "literal subset comparisons, including repeated labels and empty draws")
    a = recursive((1, 1))
    assert a == {(1, (2,)): 1, (2, (1, 1)): 1, (2, (2,)): -1}
    # Without the subtraction of the unique collision the square of
    # a full sample from {-1,1} would be 2 instead of zero.
    assert sum(w*prod((-1)**i+1 for i in q) for (j, q), w in a.items() if w > 0) == 2
    print("REJECT omitted coincidence subtraction on the full sample from {-1,1}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    run()
