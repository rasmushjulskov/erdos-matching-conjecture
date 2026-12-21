"""Literal fractional tests for the two mark secants.

Count the misses of an injection directly on small universes and use
the inclusion ratio on larger ones. The miss is zero when every role
accepts. All probabilities use exact rational numbers.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, permutations
from math import comb


def responses(q, j, m):
    seq = [Q(comb(q-j,a),comb(q,a)) for a in range(m+1)]
    if q <= 10:
        for a,val in enumerate(seq):
            total = misses = 0
            for z in permutations(range(q),a):
                total += 1
                misses += all(i>=j for i in z)
            assert val==Q(misses,total)
    return seq


def cost(m,b,z,t,p):
    return (m*(1-z)*t+(m*z-1-(m-1)*b)*p)/(m-1)


def check():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    count = mixed = 0
    for m in range(2,10):
        for t in (2,3,7,23,200):
            for j in (t,t-1):
                row = responses(m*t-1,j,m-1)+[Q(0)]
                link = responses((m+1)*t-1,j,m)+[Q(0)]
                base,z = link[m],link[m-1]
                for h in combinations_with_replacement(range(5),m+1):
                    # h gives success in increasing order. The first
                    # entry is the exterior label, then the last mark.
                    x,p = Q(h[0],4),1-Q(h[1],4)
                    u = Q(4*m-sum(h[1:]),4*m)
                    a = sum(i>0 for i in h[1:])
                    b = a + int(x>0)
                    assert p<=m*u and u<=p
                    if a<m:
                        assert p==1
                    for d in (1,2):
                        mean = sum(row[sum(i>s for i in h[1:])] for s in range(4))/4
                        bound = cost(m,Q(0),row[m-1]**d,u,p)
                        assert row[a]**d <= mean**d <= bound
                    mid = sum(link[sum(i>s for i in h)] for s in range(4))/4
                    sharp = cost(m,base,z,u,p)
                    assert 0<=sharp<=(1-base)*u
                    assert link[b]+base*x<=mid+base*x<=base+sharp
                    count+=1
                    mixed += any(0<i<4 for i in h)
    # A missing first mark and two successful later marks. Reading
    # the last mark would give p=0, which fails on the lower layer.
    v = responses(5,1,2)
    assert v[2]==Q(3,5) and cost(3,Q(0),v[2],Q(1,3),Q(0))==Q(1,5)
    print("PASS row and label tests",count,"including fractional profiles",mixed)
    print("reversed last mark m=3 t=2 lower",v[2],"exceeds",Q(1,5))


if __name__ == '__main__':
    check()
