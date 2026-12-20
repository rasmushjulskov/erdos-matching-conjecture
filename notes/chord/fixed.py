"""Rigorous point certificates from arbitrary real factor hints."""
from flint import arb, arb_mat, ctx
from math import isfinite
from fractions import Fraction as Q
import sys
import numpy as np
from scipy import sparse
from time import perf_counter

from model import Chord
from bounds import Bounds, strengthen, validate
from correct import Adjust
from search import evaluate, point
import witness


def ball(q):
    return arb(q.numerator)/q.denominator


def factors_to_weights(s, factors):
    """Expand sums of squares in the unscaled triangle convention."""
    eq, positive, *matrices = factors
    matrices = iter(matrices)
    eq, positive = iter(eq), iter(positive)
    weights = []
    for _, row, d in s.blocks:
        assert row == len(weights)
        if d == 0:
            weights.append(arb(float(next(eq))))
        elif d == 1:
            val = arb(float(next(positive)))
            weights.append(val*val)
        else:
            R = arb_mat(next(matrices).tolist())
            assert R.nrows() == d
            W = R*R.transpose()
            weights.extend((1 if i == j else 2)*W[i, j]
                           for i in range(d) for j in range(i+1))
    return weights


def verify(s, parameters, factors):
    """Positive output proves infeasibility for the supplied point."""
    assert all(isinstance(z, Q) for z in parameters.values())
    inputs = {k: ball(z) for k, z in parameters.items()}
    coefs = s.graph.evaluate(inputs, ball)
    validate(s.model, lambda i: coefs[i])
    z = factors_to_weights(s, factors)
    r = [arb(0) for _ in s.monoms]
    for i, j, ptr in s.indices:
        r[j] += z[i]*coefs[ptr]
    bounds = Bounds(s.model).all()
    cost = sum(w*abs(a) for a, w in zip(r[1:], bounds[1:]))
    gap = -r[0]-cost
    if not gap.is_finite() or not gap > 0:
        raise ArithmeticError((gap, -r[0], cost))
    witness.point(s,parameters,factors)
    return gap


class Engine(Adjust):
    def __init__(self, m):
        super().__init__(m.system)
        self.bounds = np.array(Bounds(m).all()[1:], float)

    def scaling(self, mat, exponent=.55):
        size = abs(mat)@np.r_[1., self.bounds]
        scale = np.maximum(1, size)**(-exponent)
        scale[:self.eq] = 1.
        for part, i, j, _, _ in self.pairs:
            d = scale[part][i == j]
            scale[part] = np.sqrt(d[i]*d[j])
        return scale

    def project(self, mat, seed, iters=12, exponent=.55, eta=1e-12, precision=.001):
        scales = self.scaling(mat, exponent)
        data = sparse.diags(scales)@mat
        z = self.clip(seed)/scales
        score, best = -np.inf, None
        for it in range(iters):
            self.build(data, z, penalty=eta/self.bounds**2)
            err = self.A.T@z
            cost = self.bounds@abs(err)
            margin = -self.c@z
            if margin-cost > score:
                score, best = margin-cost, z*scales
            if cost < max(1e-13, margin*precision) or not isfinite(cost) or cost > 1e5:
                break
            p, move = self.push(err)
            z = z+move+self.product(z, p, p)
        return best, score

    def obtain(self, params, seed=None, verbose=False):
        mat = evaluate(self.system, params)
        then = perf_counter()
        if seed is not None:
            y, score = self.project(mat, seed, iters=6)
            if score > 1.e-10:
                return y, score, 'transfer'
        for tol, exponent in [(1e-9, .55), (1e-10, .35), (1e-8, .75)]:
            ans = self.lay.solve(mat, tol=tol)
            y, score = self.project(mat, np.array(ans.z), exponent=exponent)
            if verbose:
                print(ans.status, ans.iterations, score, round(perf_counter()-then, 2))
            if score > 1.e-11:
                return y, score, 'new'
        raise ArithmeticError((self.system.model.region, 'no dual found', score))


def make(region, mode='mixed', options='', limits=None):
    model = Chord(region, options)
    if limits:
        model.limits = limits
    strengthen(model, mode)
    return Engine(model)


if __name__ == '__main__':
    ctx.prec = 128
    engines = {region: make(region) for region in sys.argv[1].split(',')}
    old = {}
    for pair in sys.argv[2:]:
        k, r = map(int, pair.split(','))
        for region, engine in engines.items():
            ptr = perf_counter()
            params = point(k, r)
            y, _, method = engine.obtain(params, old.get(region))
            start = perf_counter()
            gap = verify(engine.system, params, engine.factors(y))
            old[region] = y
            print(k, r, region, method, round(start-ptr, 3),
                  round(perf_counter()-start, 3), 'verified', float(gap.lower()))
