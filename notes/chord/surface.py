"""Bivariate sums of squares and a remainder for the unbounded corner."""
from fractions import Fraction as Q
import sys
import time

import numpy as np
from flint import arb, arb_poly, arb_mat, ctx
from scipy import sparse
from corner import Rectangle, pairs
from curve import to_factors
from lines import transform, start_dual
from bounds import Bounds, validate
from fixed import make
from grid import limits
import witness


def matrices(s, coeffs, deg):
    i, j, ids = np.array(s.indices).T
    return {p: sparse.csc_matrix((np.array([float(w.mid()) for w in row])[ids], (i, j)),
                                 shape=(s.nrows, s.ncols))
            for p, row in zip(pairs(deg), coeffs)}


def deform(eng, mats, y, exp, eta=1e-14):
    d = eng.scaling(mats[0, 0], exp)
    z = y/d
    eng.build(sparse.diags(d)@mats[0, 0], z, penalty=eta/eng.bounds**2)
    A = {p: (sparse.diags(eng.lay.sc*d)@m).T.tocsr() for p, m in mats.items()}
    Z, P = {(0, 0): z}, {}
    for i, j in list(mats)[1:]:
        quad = np.zeros_like(z)
        err = np.zeros(eng.system.ncols)
        for k in range(i+1):
            for l in range(j+1):
                if not (k or l):
                    continue
                err += A[k, l]@Z[i-k, j-l]
                if (k, l) != (i, j):
                    quad += eng.product(z, P[k, l], P[i-k, j-l])
        err += A[0, 0]@quad
        p, w = eng.push(err[1:])
        P[i, j] = p
        Z[i, j] = w+quad
    return to_factors(eng, z, d, list(P.values()))


def encode(data, base, indices):
    """Kronecker substitution. The total degree of all products is < base."""
    assert len(data) == len(indices)
    out = [0]*(1+max(indices))
    for j, a in zip(indices, data):
        out[j] = a
    return arb_poly(out)


def weight_polys(s, facets, deg, base):
    eq, positive, *blocks = facets
    eq, positive, blocks = iter(eq), iter(positive), iter(blocks)
    Z = []
    pq = pairs(deg)
    pos = [i+base*j for i, j in pq]
    pos2 = [i+base*j for i, j in pairs(2*deg)]
    lookup = {p: k for k, p in enumerate(pairs(2*deg))}
    for _, row, d in s.blocks:
        assert row == len(Z)
        if d == 0:
            Z.append(encode(next(eq).tolist(), base, pos))
        elif d == 1:
            w = encode(next(positive).tolist(), base, pos)
            Z.append(w*w)
        else:
            R = [arb_mat(r.tolist()) for r in next(blocks)]
            assert len(R) == len(pq) and all(t.nrows() == d for t in R)
            coefs = [arb_mat(d, d) for _ in pos2]
            for i, a in enumerate(R):
                h, l = pq[i]
                for j, b in enumerate(R[:i+1]):
                    t, v = pq[j]
                    term = a*b.transpose()
                    coefs[lookup[h+t, l+v]] += term if i == j else term+term.transpose()
            for i in range(d):
                for j in range(i+1):
                    Z.append((1 if i == j else 2)*encode([m[i, j] for m in coefs], base, pos2))
    return Z


def check_bounds(s, coeffs, error):
    def enclose(i):
        return coeffs[0][i]+arb(0, 1)*(error[i]+sum(abs(row[i]) for row in coeffs[1:]))
    validate(s.model, enclose)


def check(s, coeffs, error, facets, deg, order, timing=False):
    """Return rigorous upper costs for the four half rectangles and the whole."""
    ptr = time.perf_counter()
    assert len(coeffs) == len(pairs(order-1))
    check_bounds(s, coeffs, error)
    base = order+2*deg
    z = weight_polys(s, facets, deg, base)
    clock = [ptr, time.perf_counter()]
    bounds = Bounds(s.model).all()
    lookup = [i+base*j for i, j in pairs(order-1)]
    values = {}
    residual = [arb_poly() for _ in s.monoms]
    uncertainty = [arb(0) for _ in z]
    for i, j, ptr in s.indices:
        if ptr not in values:
            values[ptr] = encode([row[ptr] for row in coeffs], base, lookup)
        residual[j] += z[i]*values[ptr]
        uncertainty[i] += bounds[j]*error[ptr]
    clock.append(time.perf_counter())
    # Bound remainders without Kronecker substitution.
    rem = sum(e*sum(abs(c) for c in w.coeffs()) for e, w in zip(uncertainty, z))
    h = [arb(0) for _ in range(base*base)]
    jv = s.lookup[(s.model.ids[('v',)],)]
    rv = residual[jv].coeffs()
    if rv and rv[0]+sum(abs(c) for c in rv[1:]) < 0:
        floor = arb(1)/16 if s.model.region == 'low' and 'V' in s.model.options else arb(1)/1000
        residual[0] += residual[jv]*floor
        residual[jv] = arb_poly()
    for j, (poly, b) in enumerate(zip(residual, bounds)):
        for t, c in enumerate(poly.coeffs()):
            h[t] += b*abs(c) if t or j else c
    clock.append(time.perf_counter())
    if timing:
        print('check', np.round(np.diff(clock), 3), 'rem', float(rem),
              'base', float(h[0]), 'rest', float(sum(h[1:])))
    def cost(u, v):
        return sum(c*u**(idx % base)*v**(idx // base) for idx, c in enumerate(h))+rem*max(u, v)**order
    one = arb(1)
    return cost(one, one), cost(one/2, one), cost(one, one/2), cost(one/2, one/2)


def trial(eng, rect, degree=5, order=8, warm=None, timing=False, amp=1.e-7):
    reg = eng.system.model.region
    start = time.perf_counter()
    coeffs, error = rect.expand(eng.system.graph, order)
    check_bounds(eng.system, coeffs, error)
    data = matrices(eng.system, coeffs, degree)
    t1 = time.perf_counter()
    tilt = 0. if reg == 'low' else None
    for _ in range(4):
        mats = dict(zip(data.keys(), transform(eng, list(data.values()), tilt)))
        y, gap, kind = start_dual(eng, mats[0, 0], amp, warm)
        if gap > 0:
            break
        amp *= .2
        if reg != 'low' or _ > 1:
            tilt = None
        warm = None
    if gap <= 0:
        raise ArithmeticError(('no seed', gap))
    t2 = time.perf_counter()
    power = dict(low=.50, high=.40, middle=.45, far=.35).get(reg, .55)
    eta = 1.e-7 if reg == 'high' else 1.e-10
    if rect.x1 < Q(1, 1500) or rect.y1 < Q(1, 1500):
        eta = max(eta, 1.e-8)
    factors = deform(eng, mats, y, power, eta)
    t3 = time.perf_counter()
    v = check(eng.system, coeffs, error, factors, degree, order, timing)
    if v[0].is_finite() and v[0] < 0:
        witness.rectangle(eng.system,rect,degree,order,factors)
    if timing:
        print(reg, kind, 'seed', gap, 'times', np.round(np.diff([start, t1, t2, t3]), 3),
              'costs', [float(h.upper()) for h in v])
    return v, y, kind


if __name__ == '__main__':
    ctx.prec = 128
    degree, order = map(int, sys.argv[2:4])
    rect = Rectangle(*map(Q, sys.argv[4:8]))
    for name in sys.argv[1].split(','):
        e = make(name, 'core', limits=limits(name, True))
        trial(e, rect, degree, order, timing=True)
