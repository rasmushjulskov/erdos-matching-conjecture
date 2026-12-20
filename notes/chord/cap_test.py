"""Regression witness for confusing the conditional density and its deficit."""
from fractions import Fraction as Q
from math import comb

k, r = 11, 3


def weight(k):
    d = Q(comb(k*(r-1), r), comb(k*r-1, r))
    return d/(1-d/(r-1))


m = k-1
N = k*r-1
n, f = Q(N, m*r), Q(N-1, N-r)
b, B = weight(k), weight(m)
g = 1-Q(comb(N-m, r), comb(N, r))
h = 1-Q(comb(N-m, r-1), comb(N, r-1))
mu = (1-B)*g+B*h
t = Q(comb(N-m, r-1), comb(N-1, r-1))
actual = f*(1-B*t/r-mu)/b
wrong = f*(1-B*(h*n-n+1)/r-mu)/b
correct = f*(1-B*(1-h)*n/r-mu)/b
assert actual == correct == Q(638137, 715488)
assert actual-wrong == Q(7961, 3443286)
print('star', (k, r), 'upper', g, 'lower', h, 'mark', actual, 'excess', actual-wrong)
