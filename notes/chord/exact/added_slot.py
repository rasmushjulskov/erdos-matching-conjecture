"""Reconstruct the auxiliary Gram matrices by one-slot extensions.

Only the formula for a single harmonic psi is used to evaluate a vector.
Use actual sizes and intersection counts, including the missing directions
at degree r. All coordinates are rational after rescaling lower directions.
"""
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import comb
from three_matrix import gram


def direct(r,d,ab):
    n = 3*r-1
    a,b = [r-int(i=='h') for i in ab]
    c = n-a-b
    groups = (a,b,c)

    @cache
    def norm(k):
        return Q(comb(k,d)*comb(n-d+1,d),comb(n,d)*comb(n-k,d))

    @cache
    def chi(k,i):
        # psi for a k-slot group at intersection i, divided by its norm squared.
        if k<d:
            return Q(0)
        return Q((-1)**(d-i)*comb(k-i,d-i),comb(n-k,d-i))/norm(k)

    delta = norm(r-1)/norm(r)
    scales = [delta if k==r-1 else Q(1) for k in groups]

    def at(cell):
        """Five representing arrays at the given intersection sizes, divided by sqrt(P_r)."""
        if any(i>k for i,k in zip(cell,groups)):
            return [Q(0)]*5
        v = [m*chi(k,i) for m,k,i in zip(scales,groups,cell)]
        for k,i in zip(groups[:2],cell[:2]):
            # Distribution of |J intersect (A plus a random new slot)|.
            def added(p):
                # chi(k+1,d+1) is undefined when i=d, but p=0.
                return (1-p)*chi(k+1,i) + (p*chi(k+1,i+1) if p else 0)
            v.append(Q((n-k)*(k+1),d*(n-d+1)) *
                     (added(Q(cell[2],c))-added(Q(d-i,n-k))))
        return v

    # Apply the five defining functionals to the representing arrays.
    u = [at(cell) for cell in ((d,0,0),(0,d,0),(0,0,d))]
    G = [[m*z*norm(r) for z in row] for m,row in zip(scales,u)]
    for i,k in enumerate((a,b)):
        row = at((0,d-1,1) if i else (d-1,0,1))
        G.append([norm(r)*Q(n-k,n-d+1)*(v+Q(k-d+1,n-k)*z) for v,z in zip(row,u[i])])
    assert G == list(map(list,zip(*G)))
    if a==b:
        proj = [(0,1),(2,),(3,4)]
        G = [[sum(G[i][j] for i,j in product(I,J))/(len(I)*len(J)) for J in proj]
             for I in proj]
        groups = (a,c)
    return G, groups, delta


def test(r,d,ab):
    G, groups, delta = direct(r,d,ab)
    u = Q((-1)**d * comb(r,d),comb(2*r-1,d))
    def scaled(s):
        A = gram(ab,Q(1,r),Q(d,r),Q(1,d),u,s)
        z = [s if k<r else 1 for k in groups] + [1]*(len(A)-len(groups))
        return [[a*z[i]*z[j] for j,a in enumerate(row)] for i,row in enumerate(A)]

    # Each entry after scaling is an even polynomial in s of degree at most four.
    x,y,z = [scaled(Q(s)) for s in range(3)]
    assert y==scaled(Q(-1)) and z==scaled(Q(-2))
    for i,j in product(range(len(G)),repeat=2):
        a,b,c = x[i][j],y[i][j],z[i][j]
        quad = (c-4*b+3*a)/12
        val = a + (b-a-quad)*delta + quad*delta**2
        assert val == G[i][j], (r,d,ab,i,j,val,G[i][j])
    return len(G)**2


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    top = 36
    total = sum(test(r,d,ab) for r in range(3,top+1) for d in range(1,r+1)
                for ab in ('gg','gh','hh'))
    print('PASS added-slot Gram entries',total,'for 1 <= d <= r <=',top)
