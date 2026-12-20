"""One varying integer parameter, including the infinite end."""
from fractions import Fraction as Q
import sys
from time import perf_counter
from math import floor, ceil
from flint import arb, ctx
from scipy import sparse
import numpy as np

from bounds import validate
from curve import matrices, deformation, proof_cost
from fixed import make, ball
from grid import limits, BULK, one
from search import point
from segments import Segment
import witness


def transform(eng, mats, tilt):
    if tilt is None:
        return mats
    j = eng.system.lookup[(eng.system.model.ids[('v',)],)]
    n = mats[0].shape[1]
    trans = sparse.eye(n, format='lil')
    trans[0, 0] = 0.
    trans[j, 0] = trans[0, j] = 1.
    trans[j, j] = -tilt
    return [mat@trans.tocsc() for mat in mats]


def start_dual(eng, mat, amp, warm=None, shrink=.55, tol=4e-10):
    if warm is not None:
        y, margin = eng.project(mat, warm, iters=6, precision=1e-6,
                                exponent=shrink, eta=1e-14)
        if margin > 0:
            return y, margin, 'warm'
    base = amp*eng.lay.diag*eng.scaling(mat, 1)
    ans = eng.lay.solve(mat, base=base, tol=tol)
    y, margin = eng.project(mat, np.array(ans.z)+base, iters=14, precision=1e-7,
                            exponent=shrink, eta=1e-14)
    return y, margin, 'new'


def fit(eng, seg, deg=7, warm=None, debug=False):
    """Return a certified fraction of the interval about its centre."""
    s = eng.system
    reg = s.model.region
    start = perf_counter()
    vals = seg.expand(s.graph, deg+3)
    validate(s.model, lambda i: vals[i](arb(0, 1)))
    data = matrices(s, vals, deg)
    tilt = .08 if reg == 'low' else None
    amp = {'low': 1.e-7, 'high': 5.e-7, 'middle': 1.e-7, 'far': 5.e-8}.get(reg, 4e-8)
    for trial in range(4):
        mats = transform(eng, data, tilt)
        y, gap, method = start_dual(eng, mats[0], amp, warm)
        if debug:
            print('base', reg, trial, method, gap, round(perf_counter()-start, 2))
        if gap > 0:
            break
        amp *= .15
        warm = None
        tilt = None
    else:
        raise ArithmeticError(('centre unavailable', reg, gap))
    t1 = perf_counter()
    best = (Q(0), 0.)
    best_factors = None
    for exp in ((.8, .55) if reg == 'low' else (.55, .75)):
        # Near a zero endpoint some constraint columns can disappear.
        # Damping prevents a blowup of the least-squares suggestion.
        eta = 1e-8 if seg.center < Q(1, 2000) else 1e-14
        f = deformation(eng, mats, y, exp, eta)
        h = proof_cost(s, vals, f)
        if debug:
            print('terms', exp, ' '.join('%.1g' % float(c.abs_upper()) for c in h.coeffs()[:deg+4]))
        for i in [16, 14, 12, 10, 8, 6, 4, 3, 2, 1]:
            ratio = Q(i, 16)
            value = -h(ball(ratio))
            if value.is_finite() and value > 0:
                candidate = (ratio,float(value.lower()))
                if candidate > best:
                    best,best_factors = candidate,f
                break
        if best[0] >= Q(1, 2):
            break
    witness.line(s,seg,best[0],deg,deg+3,best_factors)
    return *best, y, method, (t1-start, perf_counter()-t1)


def sample(engines, axis, other, left, right, order):
    seg = Segment(axis, other, (left+right)/2, (right-left)/2)
    for name, engine in engines.items():
        try:
            a, gap, _, method, times = fit(engine, seg, order, debug=True)
            print('sample', name, seg, a, gap, method, np.round(times, 3))
        except ArithmeticError as error:
            print('miss', name, seg, str(error))


if __name__ == '__main__':
    ctx.prec = 128
    regions = sys.argv[1].split(',') if sys.argv[1] != 'bulk' else BULK
    engines = {name: make(name, 'core', limits=limits(name)) for name in regions}
    for spec in sys.argv[2:]:
        axis, other, left, right, order = spec.split(',')
        sample(engines, axis, int(other), Q(left), Q(right), int(order))
