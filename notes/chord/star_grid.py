"""Finite parameter rectangle for the system with marked labels."""
from fractions import Fraction as Q
import sys
import time
from flint import ctx
import numpy as np

from marked import BINS
from stars import engine
from search import evaluate, point
from fixed import verify


def refine(eng, mat, y, warm):
    for eta, exponent, precision in [(1e-10, .55, .02), (1e-7, .55, .01)]:
        z, margin = eng.project(mat, y, iters=5 if warm else 8, exponent=exponent,
                                eta=eta, precision=precision)
        if margin > 1e-10:
            return z, margin
        if not np.isfinite(margin) or margin < -.1:
            break
    return None, margin


def find(eng, p, seeds):
    s = eng.system
    mat = evaluate(s,p)
    for seed in seeds:
        if seed is not None:
            y, gap = refine(eng,mat,seed,True)
            if y is not None:
                return y, 'warm', float(verify(s,p,eng.factors(y)).lower())
    for amp, tol in [(0,1e-9),(1e-9,1e-10),(0,1e-11)]:
        base = amp*eng.lay.diag*eng.scaling(mat,1)
        res = eng.lay.solve(mat,base=base,tol=tol)
        y, gap = refine(eng,mat,np.array(res.z)+base,False)
        if y is not None:
            return y, 'new', float(verify(s,p,eng.factors(y)).lower())
    raise ArithmeticError(gap)


def run(engines,k0,k1,r0,r1):
    count = fresh = 0
    worst = float('inf')
    prev = {}
    start = time.perf_counter()
    for r in range(r0,r1+1):
        this = {}
        for k in range(k0,k1+1):
            p = point(k,r)
            for name,eng in engines.items():
                neighbors = [this.get((k-1,name)), prev.get((k,name))]
                if r > k:
                    neighbors.reverse()
                try:
                    y,method,gap = find(eng,p,neighbors)
                except ArithmeticError as error:
                    print('failed',k,r,name,error)
                    continue
                this[k,name] = y
                count += 1
                fresh += method == 'new'
                worst = min(worst,gap)
                print('pass', k, r, name, method, '%.9g' % gap)
        prev = this
        print('row', r, count, fresh, round(time.perf_counter()-start,1))
    total = len(engines)*(k1-k0+1)*(r1-r0+1)
    if count != total or not worst > 0:
        raise ArithmeticError((count,total,worst))
    print('verified', count, 'minimum', worst)


if __name__ == '__main__':
    ctx.prec = 128
    regions = sys.argv[1].split(',') if sys.argv[1]!='all' else BINS
    engines = {name:engine(name) for name in regions}
    run(engines, *map(int,sys.argv[2:6]))
