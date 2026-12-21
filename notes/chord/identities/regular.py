"""Prove each actual divisor is nonzero before any cancellation.

Take m=2+u and r=3+v, with u,v >= 0. Write each of the four weights
as z/(1+z) with z>0. After multiplying by positive powers of 1+z, demand
all coefficients of one sign, and some such term independent of u,v.
"""
from functools import cache
from math import prod

from flint import fmpz_mpoly_ctx


CTX = fmpz_mpoly_ctx.get(("m", "r", "b", "B", "bt", "Bt"))
U, V, *Z = CTX.gens()


@cache
def verify(terms):
    if not terms:
        raise ArithmeticError("identically zero divisor")
    d = [max(p[i] for p, _ in terms) for i in range(2, 6)]
    expanded = sum(
        a * (U+2)**p[0] * (V+3)**p[1] *
        prod(z**i * (1+z)**(j-i) for z, i, j in zip(Z, p[2:], d, strict=True))
        for p, a in terms
    )
    sign = 1 if expanded.leading_coefficient() > 0 else -1
    if not all(a*sign > 0 for p, a in expanded.terms()):
        raise ArithmeticError(("divisor sign undetermined", str(CTX.from_dict(dict(terms)))))
    if not any(p[0] == p[1] == 0 for p, _ in expanded.terms()):
        raise ArithmeticError(("divisor vanishes at m=2, r=3", str(CTX.from_dict(dict(terms)))))


def guard(poly):
    verify(tuple(poly.terms()))


def report():
    info = verify.cache_info()
    print("PASS", info.currsize, "distinct divisor numerators checked before cancellation")
    rejected = [U-2, V-3, U*V+V-9, U*V-6, U*V-7, Z[0]-Z[1], Z[2]*(1-Z[3])*(V-3)]
    for p in rejected:
        try:
            guard(p)
        except ArithmeticError:
            continue
        raise AssertionError(("false strict sign accepted", str(p)))
    print("PASS", len(rejected), "vanishing or sign-changing divisors rejected")
