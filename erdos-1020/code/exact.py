"""Integer verification of the signed sum of polynomial square tests."""

from functools import lru_cache as memo
from fractions import Fraction as Q
from math import comb
from flint import fmpz_mat
from box import Poly, Ring, norm
from radii import radii


@memo(None)
def convert(n, back=False):
    """Integer basis changes, either T_j to powers, or powers to T_j multiplied by 2^(n-1)."""
    T = fmpz_mat(n, n)
    for j in range(n):
        if back:
            for i in range(j + 1):
                T[abs(j - 2 * i), j] += comb(j, i) << (n - 1 - j)
        else:
            for i, c in enumerate(Poly.chebyshev_t(j)):
                T[i, j] = c
    return T


def basis(v, n, m, back=False):
    lanes = v.ncols()
    if m == 1:
        return (convert(n, back) * v).transpose().tolist()
    tmp = convert(n, back) * fmpz_mat(n, lanes * m, v.entries())
    tm = convert(m, back) * fmpz_mat(m, n * lanes, tmp.transpose().entries())
    res = fmpz_mat(m * lanes, n, tm.entries()).tolist()
    return [sum((res[j * lanes + lane] for j in range(m)), []) for lane in range(lanes)]


def squares(n, m, d, coef, rows):
    # coeffs n x m x (rows * rank), last axis lists all rows of contributing vectors
    count = len(coef)
    assert count % (n * m * rows) == 0
    rank = count // (n * m * rows)
    if not rank:
        return [Poly()] * (rows * (rows + 1) // 2)
    cols = basis(fmpz_mat(n * m, rank * rows, coef), n, m)
    R = []
    for h in cols:
        p = Poly()
        if m == 1:
            p = Poly(h)
        else:
            for j in range(m):
                for i in range(n):
                    if h[n * j + i]:
                        p[d * j + i] = h[n * j + i]
        R.append(p)
    Z = []
    for i in range(rows):
        for j in range(i + 1):
            v = Poly()
            for u in range(rank):
                v += R[i * rank + u] * R[j * rank + u]
            Z.append(v * (1 if i == j else 2))
    return Z


def check(s, cell, n, m, cost, deg):
    """A negative result certifies the entire rectangle for this case."""
    assert type(n) is type(m) is int and min(n, m) > 0
    assert all(type(v) is int for row in cost.values() for v in row)
    assert (cell.d > 0 or n == 1) and (cell.d > 1 or m == 1)
    if type(deg) is int:
        a = deg if cell.d >= 1 else 0
        b = deg if cell.d == 2 else 0
    else:
        a, b = deg
    assert type(a) is type(b) is int
    assert a >= int(cell.d > 0) and b >= int(cell.d > 1)
    assert cost.keys() <= {key for key, _, _ in s.blocks}
    A = a + 2 * n - 1
    B = b + 2 * m - 1
    ring = Ring(a, b, A)
    assert ring.d >= 2 * a + 1 and ring.d >= A
    inputs = cell.args(ring)
    val = s.eval(inputs, ring)
    Z = []
    for key, k, j in s.blocks:
        coeff = cost.get(key, [])
        Z.extend(squares(n, m, ring.d, coeff, k))
    he = [norm(z) for z in Z]
    out = [Poly() for _ in s.names]
    err = [0] * len(out)
    for i, j, z in zip(*s.layout):
        if not he[i]:
            continue
        v = val[z]
        out[j] += Z[i] * v.c
        err[j] += he[i] * v.e
    bd = radii(s)
    # Polynomials in two variables, bidegree < (A,B).
    mat = fmpz_mat(len(out), A * B)
    for h, p in enumerate(out):
        for index, c in enumerate(p.coeffs()):
            j, i = divmod(index, ring.d)
            assert not c or (j < B and i < A)
            if c:
                mat[h, i * B + j] = c
    cs = basis(mat.transpose(), A, B, True)
    H = 1 << (A + B - 2)
    z0 = int(cs[0][0])
    const = min(z0, 0) * 2 + sum(abs(int(t)) for t in cs[0])
    dc = sum(Q(w) * v for w, v in zip(bd, err)) * H
    rest = sum(Q(w) * sum(abs(int(t)) for t in ts) for w, ts in zip(bd[1:], cs[1:]))
    return Q(const + dc + rest, max(1, -z0))
