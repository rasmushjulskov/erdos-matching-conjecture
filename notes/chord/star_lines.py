"""One-parameter certificates for the marked restrictions."""
from fractions import Fraction as Q
import sys
import time

from flint import ctx, arb
import numpy as np
from bands import cover
from bounds import validate
from curve import matrices, deformation, proof_cost
from fixed import ball
from marked import BINS
from stars import engine
from star_grid import find
import witness


def center(eng, mat, warm, axis):
    if warm is not None:
        for reg in [1.e-7, 1.e-9]:
            y, gap = eng.project(mat,warm,iters=5,eta=reg,precision=.01)
            if gap > 1e-8:
                return y, gap, 'warm'
            if not np.isfinite(gap) or gap < -.1:
                break
    for amp,tol in [(0,1e-9),(0,1e-11),(1.e-9,1e-10)]:
        base = amp*eng.lay.diag*eng.scaling(mat,1)
        res = eng.lay.solve(mat,base=base,tol=tol)
        y0 = np.array(res.z)+base
        for reg in [1e-10, 1e-8, 1e-7]:
            y,gap = eng.project(mat,y0,eta=reg,iters=6,precision=.002)
            if gap > 1.e-9:
                return y,gap,'new'
            if not np.isfinite(gap) or gap < -.1:
                break
    raise ArithmeticError(('no seed',gap))


def fit(eng, seg, deg, warm, verbose=False):
    s = eng.system
    vals = seg.expand(s.graph,deg+2)
    validate(s.model,lambda i:vals[i](arb(0,1)))
    data = matrices(s,vals,deg)
    y,score,kind = center(eng,data[0],warm,seg.variable)
    if seg.variable=='y':
        choices = [(.7,1.e-7),(.6,1.e-9),(.45,1.e-8)]
    else:
        choices = [(.65,1.e-8),(.55,1.e-7),(.45,1.e-9)]
    if seg.center < Q(1,1000):
        choices = [(.5,1.e-8),(.45,1.e-7),(.6,1.e-6)]
    best=(Q(0),0.)
    best_factors = None
    for exp,eta in choices:
        f=deformation(eng,data,y,exp,eta)
        h=proof_cost(s,vals,f)
        if verbose:
            print('trial',seg,score,kind,exp,eta,' '.join('%.2g'%float(c)for c in h.coeffs()[:deg+3]))
        for n in (16,14,12,10,8,6,4,3,2,1):
            frac = Q(n,16)
            gap = -h(ball(frac))
            if gap.is_finite() and gap > 0:
                candidate = (frac,float(gap.lower()))
                if candidate > best:
                    best,best_factors = candidate,f
                break
        if best[0] >= (Q(7,8) if seg.center==seg.radius else Q(1,2)):
            break
    witness.line(s,seg,best[0],deg,deg+2,best_factors)
    return *best,y,kind,None


def run(engines,axis,start,stop,cut,degree):
    begin=time.perf_counter()
    for other in range(start,stop+1):
        for name,eng in engines.items():
            n,trials,gap=cover(eng,axis,other,cut,degree,name,fit,find)
            print('line',name,axis,other,cut,n,trials,'%.9g'%gap,round(time.perf_counter()-begin,2))


if __name__ == '__main__':
    ctx.prec = 128
    regions = sys.argv[1].split(',') if sys.argv[1]!='all' else BINS
    axis = sys.argv[2]
    opts = sys.argv[7] if len(sys.argv)>7 else ''
    exterior = Q(1,20) if axis=='y' else Q(1,25)
    engines = {name:engine(name,options=opts,exterior=exterior) for name in regions}
    run(engines,axis,*map(int,sys.argv[3:7]))
