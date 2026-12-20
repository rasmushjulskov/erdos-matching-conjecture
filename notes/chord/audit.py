"""Small literal instances. These checks are independent of dual discovery."""
from itertools import combinations
from functools import cached_property, lru_cache
from math import comb, prod

import numpy as np
from scipy import sparse
from search import Chord, Layout, evaluate, point, floats


class Rows:
    def __init__(self, k, r):
        N = k*r - 1
        self.k, self.r, self.N = k, r, N
        self.X, self.Y = [np.array(list(combinations(range(N), d))) for d in (r, r-1)]
        lookup = {tuple(y): j for j, y in enumerate(self.Y)}
        self.del_ix = np.array([[lookup[tuple(x[:j])+tuple(x[j+1:])] for j in range(r)]
                                for x in self.X])
        self.labels = np.arange(N)
        self.inc = np.eye(N)[self.X].sum(axis=1)
        self.param = floats(point(k, r))

    @cached_property
    def K(self):
        rows = self.X
        n = len(rows)
        data = np.array([sum(1 << int(i) for i in x) for x in rows], dtype=np.int64)
        mats = []
        for i in range(0, n, 192):
            mats.append(sparse.csr_matrix((data[i:i+192, None] & data[None, :]) == 0))
        return sparse.vstack(mats)*(1/comb(self.N-self.r, self.r))

    def family(self, seed):
        if seed == 0:
            return [(row[:, 0] < self.k-1).astype(float) for row in (self.X, self.Y)]
        rng = np.random.default_rng(seed)
        weights = np.sort(rng.random(self.N))[::-1]
        xs, ys = (weights[row].sum(axis=1) for row in (self.X, self.Y))
        b = self.param['b']
        for cut in np.linspace(.59, .93, 35):
            g = (xs >= np.quantile(xs, 1-cut)).astype(float)
            ok = np.ones(len(ys))
            ok[self.del_ix[g == 0].ravel()] = 0
            h = (1-b)*(1-g.mean())/b
            if h <= ok.mean():
                order = np.argsort(-ys)
                order = order[ok[order] == 1]
                accept = np.zeros(len(ys))
                accept[order] = np.clip(h*len(ys)-np.arange(len(order)), 0, 1)
                return g, accept
        raise AssertionError('no equality test instance')


class Example:
    def __init__(self, rows, model, seed):
        self.rows, self.model, self.seed = rows, model, seed
        self.k, self.r, self.N = k, r, N = rows.k, rows.r, rows.N
        b, B = rows.param['b'], rows.param['B']
        self.b, self.B, self.A = b, B, 1-B
        self.s = r*(N-r)/(N*(N-1))
        self.G, self.H = g, h = rows.family(seed)
        self.w = w = h[rows.del_ix].mean(axis=1)
        self.T = T = (1-B)*g+B*w
        self.rho = r/(N-r)
        self.U = (1-B-rows.K@T)/(self.rho*b)
        self.J = (h.mean()-rows.K@w)/self.rho
        self.c = rows.inc.T@(T-T.mean())/(self.s*len(g)*b)
        assert np.all(np.diff(self.c) <= 1e-10)
        self.v = self.s*sum(self.c**2)
        self.states = dict(g=g, h=h, w=w, d=1-g, v=g-w, p=1, o=1, t=T)
        self.rawjoint()

    @lru_cache(None)
    def moment(self, lower, p):
        group = self.rows.Y if lower else self.rows.X
        return np.ones(len(group))*prod((self.c[group]**j).sum(axis=1) for j in p)

    def rawjoint(self):
        rows = self.rows
        feat = []
        for t, p in self.model.features:
            raw = self.states[t]*self.moment(t == 'h', p)
            feat.append(raw[rows.del_ix].mean(axis=1) if t == 'h' else raw)
        mat = np.stack(feat, axis=1)
        n = len(mat)
        centered = mat-mat.mean(axis=0)
        q = rows.inc.T@centered/(n*self.s)
        self.first = self.s*(q.T@q)
        self.move = -centered.T@(rows.K@centered)/(self.rho*n)

    def value(self, sym):
        tag, *w = sym
        if tag == 'v':
            return self.v
        if tag == 'e':
            return self.G.mean()-self.H.mean()
        if tag == 'h1':
            return self.first[4, 4]
        if tag in ('first', 'move'):
            return getattr(self, tag)[tuple(w)]
        if tag == 'power':
            return self.s*sum(self.c**w[0])
        if tag == 'raw':
            t, p = w
            return np.mean(self.states[t]*self.moment(t == 'h', p))
        if tag == 'field':
            t, field, p = w
            data = self.states[t]*self.moment(t == 'h', p)
            if t == 'h':
                data = data[self.rows.del_ix].mean(axis=1)
            return np.mean(data*getattr(self, field))
        if tag == 'square':
            t, f, g = w
            return np.mean(self.states[t]*getattr(self, f)*getattr(self, g))
        raise KeyError(sym)

    def vector(self):
        values = [self.value(sym) for sym in self.model.symbols]
        return np.array([prod(values[i] for i in mon) for mon in self.model.system.monoms])

    def check(self, mat, layout):
        y = mat@self.vector()
        err = np.max(np.abs(y[:layout.eq]), initial=0.)
        worst = (err, 'equality')
        for name, row, d in self.model.system.blocks:
            if d != 1 or (self.seed and name in ('residual cap', 'first', 'clique gap', 'boundary cap')):
                continue
            worst = max(worst, (-y[row], name))
        for name, M in layout.unvec(y*layout.sc):
            if self.seed and (name.startswith(('residual', 'smaller rank', 'boundary True',
                                              'boundary cap', 'range'))):
                continue
            worst = max(worst, (-np.linalg.eigvalsh(M)[0], name))
        if worst[0] > 1e-7:
            raise AssertionError((self.k, self.r, self.seed, worst))
        return worst


def check_star(m):
    # Work with exact star counts including the conditional singleton event.
    from fractions import Fraction as Q
    for k in (5, 6, 8, 12, 25, 50, 100):
        for r in (3, 4, 5, 8, 15, 25, 50, 100):
            N = k*r-1
            g = 1-Q(comb(N-k+1, r), comb(N, r))
            h = 1-Q(comb(N-k+1, r-1), comb(N, r-1))
            p = point(k, r)
            b, B = p['b'], p['B']
            table = m.graph.evaluate(p)
            t = Q(comb(N-k+1, r-1), comb(N-1, r-1))
            c = Q(N-1, N-r)*(1-B*t/r-(1-B)*g-B*h)/b
            assert c == table[m.cstar.i] and c <= table[m.Csharp.i]
            other = -Q(k-1, N-k+1)*c
            assert -other <= table[m.Jmax.i]
            v = Q(r*(N-r), N*(N-1))*((k-1)*c*c+(N-k+1)*other*other)
            assert v == table[m.vstar.i]
    print('56 exact star tests passed')


def main():
    m = Chord('star')
    check_star(m)
    system = m.system
    layout = Layout(system)
    for k, r in [(5, 3), (6, 3), (8, 3), (5, 4)]:
        rows = Rows(k, r)
        a = evaluate(system, rows.param)
        checks = [Example(rows, m, seed).check(a, layout) for seed in range(6)]
        print(k, r, len(rows.X), max(checks))


if __name__ == '__main__':
    main()
