"""Enumerate both selector weights and their upper chords over the integers."""
from fractions import Fraction as Q
from math import comb


def test(k,r):
    m,t = k-1,r-1
    x,y = Q(1,m),Q(1,t)
    gaps = []
    for layer in (0,1):
        j = t-layer
        def weight(roles,d):
            n = roles*t-1
            return Q(comb(n-j,m-d),comb(n,m-d))
        d = weight(k,0)
        step = d*(1-y)/(1-y+x*y) if layer else d/(1-y)
        assert weight(k,1)-d == x*step
        assert 1-d-step >= 0
        if layer and (k,r) == (5,3):
            old = d+x*d*(1-y)/(1+x*y)
            assert old == Q(50,81) and weight(k,1) == Q(2,3)
            print('regression k=5 r=3 lower',old,'actual',weight(k,1))
        for i in range(m+1):
            u,v = Q(i,m), int(i>0)
            linear = (1-d)*u
            sharp = linear-(1-d-step)*x/(1-x)*(v-u)
            assert weight(k,i)-d <= sharp <= linear
            for a in (1,2):
                anchor = weight(m,1)**a
                cut = ((anchor-x)*v+(1-anchor)*u)/(1-x)
                assert (weight(m,i)**a if i else 0) <= cut
                gaps.append(cut)
    return len(gaps)


if __name__ == '__main__':
    total = sum(test(k,r) for k in range(5,32) for r in range(3,25))
    print('both layers, sharp link chord and two powers of the reassignment weight',total)
