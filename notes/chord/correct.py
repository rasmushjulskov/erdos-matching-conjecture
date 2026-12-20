"""Numerical dual refinement. The checker does not use this module."""
from time import perf_counter
from functools import cached_property, lru_cache
import numpy as np
from scipy import sparse
from scipy.sparse.linalg import splu
from search import Layout, evaluate


@lru_cache(None)
def mixing(d):
    # Sparse map svec(P) -> svec((Y P + P Y)/2).
    i, j = np.tril_indices(d)
    row = np.arange(len(i))
    h = np.arange(d)[:, None]
    m = np.maximum(j, h)
    u = np.maximum(i, h)
    r = np.tile(row, (d, 1))
    first = m*(m+1)//2+np.minimum(j, h)
    second = u*(u+1)//2+np.minimum(i, h)
    return tuple(np.concatenate((a.ravel(), b.ravel()))
                 for a, b in [(r, r), (first, second),
                              (r*0+i, r*0+j), (r*0+h, r*0+h)])


class Adjust:
    def __init__(self, system):
        self.system = system
        self.lay = l = Layout(system)
        self.eq, self.start = l.eq, l.start
        self.pairs = []
        rows = [np.arange(l.start)]
        cols = [rows[0]]
        for name, part, i, j in l.groups:
            ri, cj, ui, vj = mixing(i[-1]+1)
            rows.append(part.start+ri)
            cols.append(part.start+cj)
            self.pairs.append((part, i, j, ui, vj))
        self.ix = np.concatenate(rows), np.concatenate(cols)
        self.sc = l.sc[self.ix[0]]/l.sc[self.ix[1]]

    def clip(self, y, floor=0):
        s = self.lay.sc
        out = y.copy()
        out[self.eq:self.start] = np.maximum(y[self.eq:self.start], floor)
        for (_, W), (part, i, j, _, _) in zip(self.lay.unvec(y), self.pairs):
            val, vec = np.linalg.eigh(W)
            mat = (vec*np.maximum(val, floor))@vec.T
            out[part] = mat[i, j]*s[part]
        return out

    def metric(self, y):
        zz = y[:self.start].copy()
        zz[:self.eq] = 1
        data = [zz]
        for (_, W), (_, _, _, i, j) in zip(self.lay.unvec(y), self.pairs):
            data.append(.5*W[i, j])
        v = np.concatenate(data)*self.sc
        return sparse.csc_matrix((v, self.ix), (len(y), len(y)))

    def product(self, y, a, b):
        # Quadratic part of (I+a/2) Y (I+b/2)
        out = np.zeros_like(y)
        s = self.lay.sc
        J = slice(self.eq, self.start)
        out[J] = .25*a[J]*b[J]*y[J]
        for part, i, j, _, _ in self.pairs:
            n = i[-1]+1
            X, Y, Z = np.empty((3, n, n))
            X[i, j] = X[j, i] = a[part]/s[part]
            Y[i, j] = Y[j, i] = y[part]/s[part]
            Z[i, j] = Z[j, i] = b[part]/s[part]
            out[part] = .25*(X@Y@Z)[i, j]*s[part]
        return out

    def build(self, mat, y, ridge=1e-14, penalty=None):
        data = (sparse.diags(self.lay.sc) @ mat).tocsc()
        self.c = data[:, 0].toarray().ravel()
        self.mat = data
        self.A = data[:, 1:]
        metric = self.metric(y)
        self.W = metric@self.A
        G = self.A.T@self.W
        if penalty is not None:
            G = G+sparse.diags(penalty)
        d = 1/np.sqrt(np.maximum(1e-34, G.diagonal()))
        self.d = d
        D = sparse.diags(d)
        M = D@G@D+ridge*sparse.eye(len(d))
        self.lu = splu(M.tocsc(), permc_spec='MMD_AT_PLUS_A', diag_pivot_thresh=0.01)
        return self

    def back(self, err):
        return -self.d*self.lu.solve(self.d*err)

    def push(self, err):
        w = self.back(err)
        return self.A@w, self.W@w

    def refine(self, mat, y, iters=4, floor=None, debug=False):
        if floor is None:
            base = -(mat.T@(self.lay.sc*y))[0]
            floor = max(1e-15, min(1e-9, base*1e-6))
        y = self.clip(y, floor)
        for l in range(iters):
            self.build(mat, y)
            err = self.A.T@y
            p, move = self.push(err)
            sec = self.product(y, p, p)
            if debug:
                print(l, 'err', np.linalg.norm(err, 1), 'p', np.max(np.abs(p)),
                      'quad', np.linalg.norm(sec, 1), 'margin', -self.c@y)
            y = y+move+sec
            if np.linalg.norm(self.A.T@y, 1) < 1e-14:
                break
        return y

    def factors(self, y):
        """Return full matrices R, where R R^T is the PSD multiplier."""
        a = [y[:self.eq], np.sqrt(np.maximum(y[self.eq:self.start], 0))]
        for _, W in self.lay.unvec(y):
            v, q = np.linalg.eigh(W)
            a.append(q*np.sqrt(np.maximum(0, v)))
        return a


def find(m, params, tol=1e-8, detail=False):
    s = m.system
    ptr = perf_counter()
    adjust = Adjust(s)
    mat = evaluate(s, params)
    ans = adjust.lay.solve(mat, tol=tol)
    ts = perf_counter()
    if detail:
        print(m.region, len(ans.z), ans.status, ans.iterations, ts-ptr)
    y = adjust.refine(mat, np.array(ans.z), debug=detail)
    if detail:
        print('done', perf_counter()-ts, -adjust.c@y, np.linalg.norm(adjust.A.T@y, 1))
    return adjust, y


if __name__ == '__main__':
    from search import Chord, point
    import sys
    for p in sys.argv[2:]:
        k, r = map(int, p.split(','))
        for region in sys.argv[1].split(','):
            m = Chord(region)
            find(m, point(k, r), detail=True)
