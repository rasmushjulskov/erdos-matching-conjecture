"""Numerical certificate discovery. No solver status is a proof."""
from fractions import Fraction as Q
from math import comb, sqrt
from time import perf_counter
import sys
import numpy as np
from scipy import sparse
import clarabel as cl

from model import Chord


def mass(k, r):
    d = Q(comb(k*(r-1), r), comb(k*r-1, r))
    return d/(1-d/(r-1))


def point(k, r):
    assert k >= 5 and r >= 3
    x, y = Q(1, k-1), Q(1, r)
    b, B = mass(k, r), mass(k-1, r)
    return dict(x=x, y=y, b=b, B=B, change=(B-b)*(1-x*y)/x,
                bt=mass(k, r-1), Bt=mass(k-1, r-1))


def floats(p):
    return {i: float(v) for i, v in p.items()}


def evaluate(s, p):
    pool = np.array(s.graph.evaluate(floats(p), float))
    rows, cols, ids = np.array(s.indices).T
    return sparse.csc_matrix((pool[ids], (rows, cols)), shape=(s.nrows, s.ncols))


class Layout:
    """svec coordinates for the search only. Dense blocks are contiguous."""
    def __init__(self, s):
        self.eq = sum(d == 0 for name, row, d in s.blocks)
        self.pos = sum(d == 1 for name, row, d in s.blocks)
        self.start = self.eq+self.pos
        self.cones = [cl.ZeroConeT(self.eq), cl.NonnegativeConeT(self.pos)]
        self.sc = np.ones(s.nrows)
        self.diag = np.zeros(s.nrows)
        self.diag[self.eq:self.start] = 1
        self.groups = []
        for name, row, d in s.blocks:
            if d <= 1:
                continue
            self.cones.append(cl.PSDTriangleConeT(d))
            ix, jx = np.tril_indices(d)
            part = slice(row, row+len(ix))
            self.sc[part] = np.where(ix == jx, 1, sqrt(2))
            self.diag[part] = ix == jx
            self.groups.append((name, part, ix, jx))

    def solve(self, mat, tol=1e-8, detail=False, weight=None, base=None):
        data = sparse.diags(self.sc) @ mat
        n = data.shape[1]
        diag = self.diag if weight is None else self.diag*weight
        A = sparse.hstack((-data[:, 1:], -diag[:, None]), format='csc')
        b = data[:, 0].toarray().ravel()
        q = np.zeros(n)
        if base is not None:
            q[:-1] = -(data[:, 1:].T @ base)
        q[-1] = 1
        P = sparse.csc_matrix((n, n))
        opt = cl.DefaultSettings()
        opt.verbose = detail
        opt.max_threads = 1
        opt.max_iter = 180
        opt.tol_feas = tol
        opt.tol_gap_abs = tol
        opt.tol_gap_rel = tol
        return cl.DefaultSolver(P, q, A, b, self.cones, opt).solve()

    def unvec(self, y):
        for name, part, i, j in self.groups:
            W = np.zeros((i[-1]+1,)*2)
            W[i, j] = W[j, i] = y[part]/self.sc[part]
            yield name, W


def run(k, r, model, verbose=False):
    s = model.system
    ptr = perf_counter()
    mat = evaluate(s, point(k, r))
    layout = Layout(s)
    ans = layout.solve(mat, detail=verbose)
    vec = np.r_[1, ans.x[:-1]]
    def val(name):
        return vec[s.lookup[(model.ids[(name,)],)]]
    check = mat.T @ (np.array(ans.z)*layout.sc)
    print(k, r, model.region, model.options, ans.status, ans.iterations,
          round(perf_counter()-ptr, 3), 'gap', format(-check[0], '.5g'),
          'residual', format(np.abs(check[1:]).sum(), '.2g'),
          'mean', round(val('e'), 4), round(val('v'), 4), flush=True)
    return ans


if __name__ == '__main__':
    regions = sys.argv[1].split(',')
    options = sys.argv[2]
    models = [Chord(t, options) for t in regions]
    for pair in sys.argv[3:]:
        k, r = map(int, pair.split(','))
        for m in models:
            run(k, r, m)
