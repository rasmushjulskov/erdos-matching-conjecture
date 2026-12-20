"""One-dimensional certificates with polynomial weights and a verified remainder."""
import sys
from time import perf_counter
from fractions import Fraction as Q
import numpy as np
from scipy import sparse
from flint import arb, arb_poly, arb_mat, ctx

from fixed import Bounds, make
from segments import Segment
from bounds import validate


def ball_weights(s, factors):
    """Sum of squares whose factors are polynomials, with dyadic coefficients."""
    eq, positive, *blocks = factors
    eq, positive, blocks = iter(eq), iter(positive), iter(blocks)
    Z = []
    for _, row, d in s.blocks:
        assert row == len(Z)
        if d == 0:
            Z.append(arb_poly(next(eq).tolist()))
        elif d == 1:
            w = arb_poly(next(positive).tolist())
            Z.append(w*w)
        else:
            R = [arb_mat(r.tolist()) for r in next(blocks)]
            assert all(m.nrows() == d for m in R)
            coefs = [arb_mat(d, d) for _ in range(2*len(R)-1)]
            for i, a in enumerate(R):
                for j, b in enumerate(R[:i+1]):
                    term = a*b.transpose()
                    coefs[i+j] += term if i == j else term+term.transpose()
            for i in range(d):
                for j in range(i+1):
                    Z.append((1 if i == j else 2)*arb_poly([m[i, j] for m in coefs]))
    return Z


def proof_cost(s, values, factors):
    """Upper bound on every possible residual as a polynomial of |t|."""
    validate(s.model, lambda i: values[i](arb(0, 1)))
    z = ball_weights(s, factors)
    r = [arb_poly() for _ in s.monoms]
    for i, j, ptr in s.indices:
        r[j] += z[i]*values[ptr]
    h = [arb(0) for _ in range(max(1, max(len(row) for row in r)))]
    # Keep a negative v coefficient using the proved bound v >= 1/1000.
    model = s.model
    jv = s.lookup[(model.ids[('v',)],)]
    if r[jv](arb(0, 1)) < 0:
        r[0] += r[jv]*(arb(1)/1000)
        r[jv] = arb_poly()
    for j, (poly, bound) in enumerate(zip(r, Bounds(s.model).all())):
        for i, c in enumerate(poly.coeffs()):
            h[i] += bound*abs(c) if i or j else c
    return arb_poly(h)


def verify(s, segment, factors, order):
    values = segment.expand(s.graph, order)
    cost = proof_cost(s, values, factors)
    gap = -cost(arb(1))
    if not gap.is_finite() or not gap > 0:
        raise ArithmeticError(gap)
    return gap


def matrices(s, values, deg):
    x, y, ids = np.array(s.indices).T
    return [sparse.csc_matrix((np.array([float(w[j].mid()) for w in values])[ids],
                               (x, y)), shape=(s.nrows, s.ncols))
            for j in range(deg+1)]


def initial(engine, mat, amp, exponent=1, tol=3e-10):
    base = amp*engine.lay.diag*engine.scaling(mat, exponent)
    ans = engine.lay.solve(mat, base=base, tol=tol)
    return engine.project(mat, np.array(ans.z)+base, iters=14, precision=1e-8, eta=1e-14)


def deformation(eng, mats, y, exponent=.55, eta=1e-14):
    d = eng.scaling(mats[0], exponent)
    z = y/d
    eng.build(sparse.diags(d)@mats[0], z, penalty=eta/eng.bounds**2)
    A = [(sparse.diags(eng.lay.sc*d)@m).T.tocsr() for m in mats]
    Z, P = [z], [None]
    for j in range(1, len(mats)):
        quad = sum((eng.product(z, P[i], P[j-i]) for i in range(1, j)), np.zeros_like(z))
        err = sum((A[i]@Z[j-i] for i in range(1, j+1)), A[0]@quad)
        p, w = eng.push(err[1:])
        P.append(p)
        Z.append(w+quad)
    return to_factors(eng, z, d, P[1:])


def to_factors(eng, z, d, transforms):
    eq, pos, *blocks = eng.factors(z)
    i, j = eng.eq, eng.start
    r = [np.column_stack([eq]+[p[:i] for p in transforms])*d[:i, None],
         np.column_stack([pos]+[p[i:j]*pos*.5 for p in transforms])*np.sqrt(d[i:j, None])]
    for R, (part, a, b, _, _) in zip(blocks, eng.pairs):
        scale = np.sqrt(d[part][a == b])[:, None]
        t = [scale*R]
        for p in transforms:
            W = np.zeros_like(R)
            W[a, b] = W[b, a] = .5*p[part]/eng.lay.sc[part]
            t.append(scale*(W@R))
        r.append(np.array(t))
    return r


def trial(region, seg, mode, deg, amp, options):
    eng = make(region, mode, options)
    start = perf_counter()
    vals = seg.expand(eng.system.graph, deg+2)
    mats = matrices(eng.system, vals, deg)
    t1 = perf_counter()
    y, score = initial(eng, mats[0], amp)
    t2 = perf_counter()
    r = deformation(eng, mats, y)
    t3 = perf_counter()
    h = proof_cost(eng.system, vals, r)
    t4 = perf_counter()
    print(region, seg, mode, deg, amp, 'score', score,
          'times', np.round(np.diff([start, t1, t2, t3, t4]), 3))
    print('cost', ' '.join('%.1g' % float(c) for c in h.coeffs()))
    for i in range(12):
        if h(arb(2)**(-i)) < 0:
            print('verified radius', seg.radius/2**i, 'gap', -h(arb(2)**(-i)))
            return
    print('no radius')


if __name__ == '__main__':
    ctx.prec = 128
    var, k, r, rad, mode, region, deg, amp = sys.argv[1:9]
    k, r = int(k), int(r)
    seg = Segment(var, r if var == 'x' else k, Q(1, k-1 if var == 'x' else r), Q(rad))
    trial(region, seg, mode, int(deg), float(amp),
          {} if len(sys.argv) == 9 else {'band': Q(sys.argv[9])})
