"""Finite audit of the single-slice construction, independent of slot harmonics.

Use two alternating label functions per degree, possibly nonorthogonal.
Sum over every ordered pair of disjoint rows for each shape at r=3 and 4.
Check restricted swaps before averaging, including d=r at lower rows.
"""
from functools import cache
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, lcm, prod


def points(s):
    while s:
        j = s & -s
        yield j
        s -= j


def subsets(s, k):
    return map(sum, combinations(points(s), k))


def audit(r):
    n = 3*r-1
    t, full = r-1, (1<<n)-1
    scale = lcm(n-t,r+1)
    degrees = [d for d in range(1,r+1) for _ in range(2)]
    lam = [d*(n-d+1) for d in degrees]
    delta = [1-Q(l,r*(n-t)) for l in lam]
    xi = [1-Q(l,(r+1)*(n-r)) for l in lam]
    rho = [Q((-1)**d*comb(r,d),comb(n-r,d)) for d in degrees]

    def channels(s):
        return [prod(((s>>((2*i+u)%n))&1)-((s>>((2*i+u+1)%n))&1)
                     for i in range(d)) for d,u in product(range(1,r+1),range(2))]

    base = {s:channels(s) for s in subsets(full,r)}
    indices = range(len(degrees))
    base_gram = [[Q(sum(v[i]*v[j] for v in base.values()),len(base)) for j in indices]
                 for i in indices]
    assert all(base_gram[i][i] > 0 for i in indices)
    assert all(not base_gram[i][j] for i,j in product(indices,repeat=2) if degrees[i]!=degrees[j])

    @cache
    def T(s):
        if s.bit_count()==r:
            return [scale*z for z in base[s]]
        moves = [base[s^i] for i in points(s if s.bit_count()>r else full^s)]
        return [sum(col)*(scale//len(moves)) for col in zip(*moves)]

    @cache
    def swap(s,i):
        moves = [T(s^i^j) for j in points(s)]
        return [len(moves)*z-sum(col) for z,col in zip(T(s),zip(*moves))]

    @cache
    def coefficients(a):
        return [Q(1) if a==r else p for p in delta]

    @cache
    def marked(A,C):
        a,c = A.bit_count(), C.bit_count()
        # Output is c*lambda*scale times M. Evaluate the unrestricted
        # conditional mean from all label choices without using a formula.
        restricted = zip(*(T(A+i) for i in points(C)))
        unrestricted = zip(*(T(A+i) for i in points(full^A)))
        M = [(a+1)*((n-a)*sum(u)-c*sum(v)) for u,v in zip(restricted,unrestricted)]
        direct = zip(*(swap(A,i) for i in points(C)))
        for p,m,v,l,row in zip(coefficients(a),M,T(A),lam,direct):
            assert p.denominator*((n-a)*sum(row)-c*l*v)+p.numerator*m==0
        return M

    def predicted(a,b,c,k):
        u,d,h,l = rho[k],delta[k],xi[k],lam[k]
        def norm(A,B):
            return Q(B,c*(n-A-1))*(1/(1-d) if A==t else h/(1-h))
        p,q,w = [d if A==t else Q(1) for A in (a,b,c)]
        j = h if c==r+1 else w
        v = u*(1-Q((n-a)*(n-b),c*l))
        return [[p,u*p*q,u*p*w,0,u*p],
                [u*p*q,q,u*q*w,u*q,0],
                [u*p*w,u*q*w,j,-u*w*b/c,-u*w*a/c],
                [0,u*q,-u*w*b/c,norm(a,b),v],
                [u*p,0,-u*w*a/c,v,norm(b,a)]]

    count = tests = 0
    for a,b in [(r,r),(r,t),(t,t)]:
        c = n-a-b
        units = [scale]*len(degrees)*3+[scale*c*l for l in lam]*2
        accumulator = [[0]*(i+1) for i in range(len(units))]
        ticks = 0
        for A in subsets(full,a):
            for B in subsets(full^A,b):
                C = full^A^B
                v = T(A)+T(B)+T(C)+marked(A,C)+marked(B,C)
                for x,row in zip(v,accumulator):
                    if x:
                        for j in range(len(row)):
                            row[j] += x*v[j]
                ticks += 1
        assert ticks==comb(n,a)*comb(n-a,b)
        count += ticks
        for i,row in enumerate(accumulator):
            X,k = divmod(i,len(degrees))
            expected = predicted(a,b,c,k)
            for j,total in enumerate(row):
                Y,h = divmod(j,len(degrees))
                value = Q(total,ticks*units[i]*units[j])
                assert value == base_gram[k][h]*expected[X][Y], (r,a,b,X,Y,k,h)
                tests += 1
    print("PASS r", r, "ordered pairs", count, "restricted swaps", marked.cache_info().currsize*len(degrees),
          "Gram entries", tests, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    for r in (3,4):
        audit(r)
