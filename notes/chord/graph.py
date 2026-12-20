"""Brute-force the shifted graph base without using the pairing criterion."""
from functools import cache
from itertools import combinations
from math import comb


def graphs(n,i=0,end=None):
    if end is None:
        end=n-1
    yield frozenset()
    for j in range(i+1,end+1):
        a = frozenset((i,b) for b in range(i+1,j+1))
        for g in graphs(n,i+1,j):
            yield a|g


def test(k):
    n=2*k-1
    count=active=0
    tight=[]
    for g in graphs(n):
        @cache
        def match(v):
            if not v:
                return True
            return any((v[0],j) in g and match(v[1:i]+v[i+1:]) for i,j in enumerate(v) if i)
        h = [j for j in range(n) if all((min(i,j),max(i,j)) in g for i in range(n) if i!=j)
             and not match(tuple(i for i in range(n) if i!=j))]
        cnt=comb(n,2)-len(g)
        count+=1
        if h:
            active+=1
            pivots=[i for i in range(1,k) if (i,n-i) not in g]
            assert pivots
            for i in pivots:
                assert all(j<i for j in h)
                assert 2*cnt >= i*(4*k-3*i-3) >= k*i
        assert 2*cnt>=k*len(h)
        if 2*cnt==k*len(h):
            tight.append(len(h))
    assert count==2**(n-1)
    assert sorted(tight)==[0,k-1]
    return count,active


if __name__ == '__main__':
    for k in range(2,7):
        print('k',k,'all, nonempty lower',test(k))
