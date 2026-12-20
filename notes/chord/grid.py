"""Finite rectangle. Every search result is individually rechecked."""
from fractions import Fraction as Q
from time import perf_counter
import sys
import numpy as np
from flint import ctx

from fixed import make, point, verify
from search import evaluate

BULK = ('low', 'high', 'middle', 'far')


def limits(region, narrow=False):
    v = dict(low=Q(1), high=Q(9, 5), middle=Q(8, 5), far=Q(5, 4), star=Q(5, 4))
    cap = Q(7, 6) if narrow and region != 'far' else Q(4, 3)
    return cap, v[region]


def one(engine, params, seeds):
    s = engine.system
    a = evaluate(s, params)
    name = 'new'
    for seed in seeds:
        if seed is None:
            continue
        y, margin = engine.project(a, seed, iters=5, precision=.03)
        if margin > 1e-10:
            name = 'warm'
            break
    else:
        for amp, exp in [(1e-7, 1), (0, 1), (1e-8, .8)]:
            base = amp*engine.lay.diag*engine.scaling(a, exp)
            ans = engine.lay.solve(a, base=base, tol=1e-9)
            y, margin = engine.project(a, np.array(ans.z)+base, precision=.01)
            if margin > 1e-10:
                break
        else:
            y, _, _ = engine.obtain(params)
    gap = verify(s, params, engine.factors(y))
    return y, name, float(gap.lower())


def grid(engines, k_min, k_max, r_min, r_max):
    count = fresh = 0
    worst = float('inf')
    prev = {}
    start = perf_counter()
    for r in range(r_min, r_max+1):
        this = {}
        for k in range(k_min, k_max+1):
            params = point(k, r)
            for region, engine in engines.items():
                neighbors = [this.get((k-1, region)), prev.get((k, region))]
                if r > k:
                    neighbors.reverse()
                try:
                    y, method, margin = one(engine, params, neighbors)
                except ArithmeticError as error:
                    print('failed', k, r, region, error, flush=True)
                    continue
                this[k, region] = y
                count += 1
                fresh += method == 'new'
                worst = min(worst, margin)
                print('pass', k, r, region, method, '%.9g' % margin, flush=True)
        prev = this
        print('row', r, count, fresh, round(perf_counter()-start, 1), flush=True)
    total = len(engines)*(k_max+1-k_min)*(r_max+1-r_min)
    if count != total or not worst > 0:
        raise ArithmeticError((count, total, worst))
    print('verified', count, 'minimum', worst, flush=True)


if __name__ == '__main__':
    ctx.prec = 128
    regions = sys.argv[1].split(',') if sys.argv[1] != 'bulk' else BULK
    engines = {name: make(name, 'core', limits=limits(name)) for name in regions}
    grid(engines, *map(int, sys.argv[2:6]))
