"""Generate and check certificates in the remaining region around the star."""
from fractions import Fraction as Q
import sys
import time
from flint import ctx
import numpy as np
from bounds import strengthen
from fixed import Engine, verify
from grid import limits, one
from search import evaluate, point
from marked import Marked, BINS


def engine(interval, mode='core', options='', narrow=False, exterior=Q(1,25)):
    m = Marked(interval, options, exterior)
    m.limits = limits('star', narrow)
    strengthen(m, mode)
    return Engine(m)


def test(k,r,eng,amps=(0, 1.e-8)):
    p = point(k,r)
    s = eng.system
    mat = evaluate(s,p)
    for amp in amps:
        start = time.perf_counter()
        base = amp*eng.lay.diag*eng.scaling(mat,1)
        result = eng.lay.solve(mat,base=base,tol=4e-10)
        seed = np.array(result.z)+base
        score = -(mat.T@(eng.lay.sc*seed))[0]
        t1 = time.perf_counter()
        y, margin = eng.project(mat,seed,iters=12,eta=1e-14)
        try:
            cert = float(verify(s,p,eng.factors(y)).lower())
        except ArithmeticError:
            cert = 0.
        cols = np.r_[1., result.x[:-1]]
        def w(name):
            return cols[s.lookup[(s.model.ids[(name,)],)]]
        ev = [round(w(i),3) for i in ('e', 'v', 'z0', 'z1', 'sep', 'z')]
        print(k,r,s.model.interval,s.model.options,amp,result.status,s.nrows,s.ncols,
              'raw %.4g'%score, 'projected %.4g'%margin, 'certified %.4g'%cert,
              [round(h,2) for h in (t1-start, time.perf_counter()-t1)],ev,flush=True)


if __name__ == '__main__':
    ctx.prec = 128
    opts, mode, regions, amps = sys.argv[1:5]
    regions = regions.split(',') if regions != 'all' else BINS
    engines = [engine(m,mode,o) for o in opts.split(',') for m in regions]
    for key in sys.argv[5:]:
        k,r = map(int,key.split(','))
        for e in engines:
            test(k,r,e,tuple(map(float,amps.split(','))))
