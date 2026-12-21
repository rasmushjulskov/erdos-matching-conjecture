"""Exact checks for the ordered covariance test with repeated coordinates."""
from fractions import Fraction
from itertools import combinations_with_replacement as ordered, product


def cycle(c, g, cap):
    def term(i, j, k):
        return (c[i]-c[j])*(g[i]-g[j])*(cap+c[k]-c[i]-c[j])
    return term(0,1,2)+term(1,2,0)+term(2,0,1)


def expansion(c, g, z):
    a,b,d = c
    u,v,w = g
    return ((z-d)*((b-a)*(v-u)+(d-b)*(w-v)+(d-a)*(w-u))
            +(w-u)*(b-a)**2+(v-u)*(b-a)*(3*(d-b)+b-a))


def centered(c, g):
    n = len(c)
    return n*sum(x*y for x,y in zip(c,g))-sum(c)*sum(g)


def check():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    cycles = tied = 0
    for c in ordered(range(-3,4),3):
        for g in ordered(range(6),3):
            for cap in (c[-1],c[-1]+1):
                assert cycle(c,g,cap)==expansion(c,g,cap)>=0
                cycles += 1
                tied += min(len(set(c)),len(set(g)))<3
    tests = 0
    for n in range(1,8):
        for c in ordered(range(-2,3),n):
            for g in ordered(range(5),n):
                a = centered(c,g)
                b = centered([x*x for x in c],g)
                assert a>=0 and (n*c[0]+sum(c))*a<=n*b<=(n*c[-1]+sum(c))*a
                tests += 1
    # Compare both proof identities on mixed profiles, including equality.
    triples = 0
    for n in range(2,10):
        for c,g in ((list(range(n)),[int(i>=n//2) for i in range(n)]),
                    ([i//2-1 for i in range(n)],[(i+1)//3 for i in range(n)])):
            a = centered(c,g)
            b = centered([x*x for x in c],g)
            total = 0
            for i,j,k in product(range(n),repeat=3):
                total += cycle((c[i],c[j],c[k]),(g[i],g[j],g[k]),c[-1])
                triples += 1
            assert total==6*((n*c[-1]+sum(c))*a-n*b)
    print("PASS cycles",cycles,"including ties",tied,"ordered lists",tests,"raw triples",triples)
    # A nonnegative first covariance alone is insufficient.
    c,g = [0,1,2],[3,0,4]
    a = Fraction(centered(c,g),36)
    b = Fraction(centered([x*x for x in c],g),36)
    assert a==Fraction(1,12) and b==Fraction(13,36)>3*a
    print("unordered c=(0,1,2), g=(3/4,0,1), first",a,"second",b,"exceeds",3*a)


if __name__ == '__main__':
    check()
