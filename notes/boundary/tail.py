"""Directed rational scalar comparisons for the large-parameter tail estimate."""
from fractions import Fraction as Q


def check():
    if not __debug__:
        raise RuntimeError('Assertions required')
    d = Q(1,24)
    V = Q(1,16)
    B = Q('.377')
    b = Q('.351')
    F = Q('1.042')
    C = Q('1.045')
    assert Q('.368')*(1+d/(2*(1-d))) < B
    assert (1-d)*Q('.367') > b
    assert 1+d/(1-d*d) < F
    assert F*(1+d*d) < C
    # Improve the bounds on x/v and e/v using the mean term.
    assert V*B**2/Q('.11') < Q('.081')
    coef = (1-B)*(1-d*d)*Q('.919')/(6*(1+d))-d/4
    linear = (1-B)**2*Q('.919')
    assert B*B < 2*coef and B*B < Q('.4')*linear
    assert V*Q('.4') == Q('.025')
    h = Q('.607')
    assert (1-B)*Q('.975') > h
    assert F*(1-b-(1-B)*h)/b < C
    # Price of the mean.
    credit = (1-B)*Q('.975')*(1-d*d)/(6*(1+d)*B)-d/(4*b)
    print('mean credit',float(credit))
    # Boundary loss, in units of x.
    j = Q('1.011')
    assert 1+d/2 < j*j
    cost1 = (1-b)/b*j*V
    # Maximal fourth moment divided by variance.
    K = F*C*C + 3*F*F*V
    assert K < Q('1.343')
    c = Q('.053')
    assert d*F*V < c*c
    upper = Q('.290')
    assert V*K < upper**2
    cost2 = (1/(2*b)+c)*upper/4
    margin = (1-d*d)*h-B-Q(4,27)*K
    print('boundary loss',float(cost1),'tail loss',float(cost2),'margin',float(margin))
    assert margin > 0 and margin+2*(credit-cost1-cost2) > 0


if __name__ == '__main__':
    check()
