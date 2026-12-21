"""Two rational comparisons for the large-m exterior fourth moment."""
from fractions import Fraction as Q
from math import comb


def checks():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    cap = Q(46,100)
    assert Q(comb(30,2),comb(44,2)) < cap         # F(15,3)
    assert (1+Q(1,15))*(2+Q(1,6)) <= Q(7,3)
    assert (1+Q(3,29))*Q(4,3) < Q(3,2)           # linear coefficient
    assert (1+Q(1,15)) < Q('1.07')
    assert Q('2.1')*Q('1.07') < Q(3,2)**2
    assert Q(3,28)+Q(1,14)**2 == Q(11,98)
    A = Q(5,2)
    for r,q,t,D,b0,b1 in [
        (3,Q(1,25),Q('.825'),Q('.968'),Q('.61'),Q('.63')),
        (5,Q(1,20),Q('.922'),Q('1.101'),Q('.69'),Q('.697')),
    ]:
        lower = ((1-Q(1,15*(r-1)))*(1-cap/r)*(1-q/(1-cap))
                 -Q(11,98))
        assert b0 < b1 < lower
        assert t*t >= 2*q*(A*A+Q('2.1')*Q('1.07'))
        assert D >= t+(A+Q('1.07'))*q
        R = (Q('1.07')+1/A)*(D*D/(4*A)+t*q*Q(9,16))
        assert b0 > D/(2*A) and (b0-D/(2*A))**2 > R
        print("PASS exterior, r >=",r,"at",q,"upper <",b0,"lower >",b1)


if __name__ == "__main__":
    checks()
