"""Moment inequalities for the finite weighted chord."""
from fractions import Fraction as Q
from algebra import Model, Poly, gram, join, outer, combine, sub
from sampling import Slices, arrays, memo, split


class Chord(Model):
    def __init__(self, region, options=''):
        super().__init__()
        self.options = options
        self.region = region
        self.x, self.y, self.b, self.B, self.change = (
            self.graph.parameter(i) for i in ('x', 'y', 'b', 'B', 'change'))
        x, y, b, B = self.x, self.y, self.b, self.B
        self.a, self.A = a, A = 1-b, 1-B
        self.law = law = Slices(x, y)
        self.n = n = law.n
        self.s0 = law.s0
        self.fac = f = (n-x*y)/(n-x)
        self.rho = x/(1-x*y)
        self.c = x*(1-y)/(1-2*x*y)
        self.d = x*(1-2*y)/(1-3*x*y)
        self.E = b/(1-y+b*y)
        self.D = (1-y)*self.E
        self.tau = y/((1+x)*(1-y))
        self.estar = es = y*self.E
        self.cstar = f*(self.D+B*es-B*y*self.E*n)/b
        self.vstar = vs = self.s0*self.cstar**2*(1+self.tau)
        self.e, self.v = e, v = self.var('e'), self.var('v')
        self.g, self.h = g, h = a+b*e, a*(1-e)
        self.mu = mu = A+(B-b)*(1-e)
        self.u = -(self.change/b)*(1-e)
        self.C = f*(1-mu)/b
        self.J = f*(mu-(A+B*y)*h*n)/b
        self.mean = dict(p=1, o=1, g=g, h=h, w=h, t=mu, v=e, d=1-g)
        self.er, self.vr = {
            'low': ((es, es+Q(1,10)), (Q(1,1000), Q(17,20)*vs)),
            'high': ((es, es+Q(1,10)), (Q(11,10)*vs, Q(9,4))),
            'middle': ((es+Q(1,10), es+Q(3,10)), (Q(1,1000), Q(9,4))),
            'far': ((es+Q(3,10), Q(61,100)), (Q(1,1000), Q(9,4))),
            'star': ((es, es+Q(1,10)), (Q(17,20)*vs, Q(11,10)*vs)),
        }[region]
        if 'V' in options and region == 'low':
            self.vr = (Q(1,16), self.vr[1])
        self.Cmax = f*(1-A-(B-b)*(1-self.er[1]))/b
        self.Jmax = f*(A+((B-b)-(A+B*y)*a*n)*(1-self.er[1]))/b
        self.Csharp = self.Cmax-f*B*y*(1-a*(1-self.er[0]))*n/b
        self.vmax = ((a*b+(B-b)**2)*(1-self.er[0]))/(b*b)
        self.base()
        self.joint()
        self.states()
        self.boundary()
        self.local()

    @memo
    def S(self, p):
        if not p:
            return Poly(1)
        if 1 in p:
            return Poly()
        if len(p) > 1:
            return self.S(p[:1])*self.S(p[1:])
        if p == (2,):
            return self.v
        return self.var('power', p[0])

    def apply(self, t, expr, p=()):
        return sum((c*self.S(s)*self.raw(t, join(p, q))
                    for (s, q), c in expr.items()), Poly())

    @memo
    def raw(self, t, p=()):
        if not p:
            return Poly(self.mean[t])
        if t in ('p', 'o'):
            return self.apply(t, self.law.mean(p, int(t == 'o')))
        if t == 'w':
            return self.apply('h', self.law.insert(p))
        if t == 'd':
            return self.raw('p', p)-self.raw('g', p)
        if t == 'v':
            return self.raw('g', p)-self.raw('w', p)
        if t == 't':
            return self.A*self.raw('g', p)+self.B*self.raw('w', p)
        if t == 'g' and len(p) == 1:
            return (self.mu*self.raw('p', p)+self.b*self.S((p[0]+1,))
                    -self.B*self.raw('w', p))/self.A
        return self.var('raw', t, p)

    @memo
    def field(self, t, z, p=()):
        if t == 't':
            return self.A*self.field('g', z, p)+self.B*self.field('w', z, p)
        if t == 'd':
            return self.field('p', z, p)-self.field('g', z, p)
        if t == 'v':
            return self.field('g', z, p)-self.field('w', z, p)
        if t == 'o':
            return sum(c*self.field('p', z, q) for (_, q), c in self.law.delete(p).items())
        if t == 'p':
            row, scale, avg = ('t', self.b, self.u) if z == 'U' else ('w', 1, 0)
            total = avg*self.raw('p', p)
            for (s, q), c in self.law.disjoint(p).items():
                cov = self.raw(row, q)-self.mean[row]*self.raw('p', q)
                total -= (c/scale)*self.S(s)*cov
            return total
        if t == 'h' and not p:
            return self.field('w', z)
        if t == 'g' and z == 'J' and not p:
            return (self.b*(self.field('w', 'U')-self.u*self.h)
                    -self.B*self.field('w', 'J'))/self.A
        return self.var('field', t, z, p)

    @memo
    def square(self, t, z, w):
        if t == 'h':
            return self.square('w', z, w)
        if t in ('o', 'p'):
            return sum(self.square(i, z, w) for i in 'wvd')
        return self.var('square', t, min(z, w), max(z, w))

    def band(self, name, C, L, D, Q2=None):
        low, high = self.c, self.c*self.d
        W = combine((1, C), (-1, L))
        T = combine((1, D), (-1, L))
        self.psd(name+' lower', combine((1, T), (low, W)))
        self.psd(name+' upper', combine((-1, T), (high, W)))
        if Q2 is not None:
            R = combine((1, Q2), (-1, L))
            self.psd(name+' square', combine((-1, R), (high-low, T), (low*high, W)))
            self.psd(name+' mixed', [r+t for r, t in zip(W, T)]
                     + [r+t for r, t in zip(T, R)])

    def base(self):
        G, F, S = self.raw, self.field, self.square
        b, A, B, g, h = self.b, self.A, self.B, self.g, self.h
        q = self.var('h1')
        lift = (1-self.y)*(1-self.x*self.y)
        C = [[g*(1-g), h*(1-g)], [h*(1-g), lift*h*(1-h)]]
        self.H1 = q
        cross = (b*G('w', (1,))-B*q)/A
        L = [[(b*b*self.v-2*A*B*cross-B*B*q)/(A*A), cross], [cross, q]]
        self.psd('linear', L)
        D = [[(b*(F(t, 'U')-self.u*G(t))-B*F(t, 'J'))/A, F(t, 'J')]
             for t in 'gw']
        jj = S('p', 'J', 'J')
        gj = (b*S('p', 'U', 'J')-B*jj)/A
        gg = (b*b*(S('p', 'U', 'U')-self.u*self.u)-2*A*B*gj-B*B*jj)/(A*A)
        self.band('base', C, L, D, [[gg, gj], [gj, jj]])
        self.base_forms = C, L, D
        self.ge('total energy', A*A*C[0][0]+2*A*B*C[1][0]+B*B*C[1][1]-b*b*self.v)
        self.ge('ordered projections', cross)
        self.ge('first', b*b*self.v-Q(3,400)*self.x-Q(11,100)*self.e)
        for t in 'wv':
            self.ge('residual cap', A*F(t, 'U')-self.rho*b*S(t, 'U', 'U'))

    def joint(self):
        G, F, A, b = self.raw, self.field, self.A, self.b
        I = [('p', (1,)), ('p', (2,)), ('p', (3,)), ('t', ()), ('h', ()),
             ('h', (1,)), ('h', (1, 1)), ('t', (1,)), ('t', (2,)),
             ('t', (3,)), ('h', (2,)), ('t', (1, 1))]
        self.features = I

        def cov(i, j):
            t, p = I[i]
            w, q = I[j]
            if t == 'h':
                val = G('h', join(p, q)) if w == 'h' else self.apply('h', self.law.insert(q), p)
            elif w == 'h':
                val = self.apply('h', self.law.insert(p), q)
            elif t == w == 't':
                val = G('w', join(p, q))+A*A*G('v', join(p, q))
            else:
                val = G('t' if 't' in (t, w) else 'p', join(p, q))
            return val-G(t, p)*G(w, q)

        def first(i, j):
            if j < 3:
                return C[i][j]
            if j == 3:
                return b*C[i][0]
            if i == j == 4:
                return self.H1
            return self.var('first', i, j)

        def move(i, j):
            t, p = I[i]
            if j < 3:
                return C[i][j]
            if j == 3:
                return b*(F(t, 'U', p)-self.u*G(t, p))
            if j == 4:
                return F(t, 'J', p)
            return self.var('move', i, j)

        C = gram(range(len(I)), cov)
        L = gram(range(len(I)), first)
        D = gram(range(len(I)), move)
        self.psd('joint linear', sub(L, [i for i in range(len(I)) if i != 3]))
        self.band('joint', *(sub(M, range(3, len(I))) for M in (C, L, D)))
        self.JC, self.JD = C, D

    def states(self):
        G, F, S = self.raw, self.field, self.square
        e, v = self.e, self.v
        one = Poly(1)
        core = [(i, one) for i in [*arrays(3), 'U', 'J']]
        extended = core + [(i, w) for i in [(), (1,), (2,), (1, 1)] for w in [e, v]]
        extended.extend([((1,)*4, one), ((), self.S((3,))), ((), self.S((4,)))])
        fourth = [(i, one) for i in [*arrays(4), 'U', 'J']]

        def entry(t, i, j):
            p, a = i
            q, w = j
            if isinstance(p, str):
                val = S(t, p, q) if isinstance(q, str) else F(t, p, q)
            elif isinstance(q, str):
                val = F(t, q, p)
            else:
                val = G(t, join(p, q))
            return a*w*val

        for t in 'wvdho':
            def form(i, j):
                z = entry(t, i, j)
                return z-entry('h', i, j) if t == 'o' else z
            self.psd('state '+t, gram(extended, form))
            if 'p' not in self.options:
                self.psd('fourth '+t, gram(fourth, form))

        support = [(i, one) for i in ((), (1,), (2,), (1, 1))]+[((), e), ((), v)]
        cap = 1-self.B/(1-self.y+self.B*self.y)
        for t in 'wvh':
            def positive(i, j):
                p, q = join(i[0], j[0]), i[1]*j[1]
                row = F(t, 'U', p)
                if t == 'h':
                    row -= ((1-self.x*self.y)*(self.A-self.h)*G(t, p)
                            + self.x*F(t, 'J', p))/self.b
                return q*row

            def small(i, j):
                p = join(i[0], j[0])
                return i[1]*j[1]*((cap-self.h)*G(t, p)+self.rho*F(t, 'J', p))
            ulist = [support[i] for i in [0,1,4,5]] if 'j' in self.options and t == 'h' else support
            self.psd('residual '+t, gram(ulist, positive))
            if t != 'h':
                self.psd('smaller rank '+t, gram(ulist[:2] if 'j' in self.options else support, small))

    def kernel(self, p, j):
        if not p:
            return (self.A*self.field('p', 'J', (j,))-self.field('t', 'J', (j,)))/self.b
        i = self.features.index(('h', p))
        z = self.features.index(('t', (j,)))
        return (self.A*self.JC[i][j-1]-self.JD[i][z])/self.b

    @memo
    def insert_field(self, p, j):
        """r times E[H(Y) P_p(Y) c_i^j U(X)] where X = Y+i."""
        G, F, S = self.raw, self.field, self.S
        x, y = self.x, self.y
        t = join(p, (j,))
        return ((F('h', 'U', p)/self.s0 - x*self.u*self.fac*G('h', p))*S((j,))
                + (1-x*y)*G('h', p)*S((j+1,))
                + x*(self.kernel(p, j)-F('h', 'U', t)))/(1-x)

    @memo
    def deletion(self, residual, p, j):
        """For j > 0 include r*c_i^j on the deleted point."""
        if j == 0:
            return self.field('w', 'U', p) if residual else self.raw('w', p)
        z = Poly()
        for u, w in split(p):
            k = j+sum(w)
            if residual:
                z += self.insert_field(u, k)
            else:
                z += (self.raw('h', u)*self.S((k,))/self.s0
                      -self.x*self.raw('h', join(u, (k,))))
        return z

    @memo
    def difference(self, residual, i, j, p):
        f = lambda q, h: self.deletion(residual, q, h)
        z = f(join(p, (i,)), j)
        if j == 0:
            return z-f(p, i)
        return self.y*(z-f(join(p, (j,)), i))

    def boundary(self):
        for p in arrays(3):
            if p:
                z = sum(self.insert_field(q, sum(v)) for q, v in split(p) if v)
                self.equal('insertion', self.field('w', 'U', p)
                           -self.field('h', 'U', p)-self.y*z)
        C = self.Csharp
        J = self.Jmax
        for residual in [False, True]:
            def f(kind, p):
                a = lambda i, j: self.difference(residual, i, j, p)
                if kind < 2:
                    return a(1+kind, 0)
                if kind == 2:
                    return a(3, 0)+a(2, 1)
                if kind == 3:
                    return a(3, 0)-3*a(2, 1)
                if kind == 4:
                    return C*C*a(1, 0)-C*a(2, 0)+a(2, 1)
                if kind == 5:
                    return J*J*a(1, 0)+J*a(2, 0)+a(2, 1)
                return 2*J*C*a(1, 0)+(C-J)*a(2, 0)-2*a(2, 1)

            indices = [(0, ()), (0, (1,)), (1, ())]
            if not residual:
                indices += [(0, (2,)), (0, (1, 1)), (1, (1,))]
            self.psd('boundary '+str(residual), gram(indices, lambda i, j:
                     f(i[0]+j[0], join(i[1], j[1]))))
            for z in range(3, 7):
                self.psd('boundary cap', gram([()] if residual else [(), (1,)],
                         lambda p, q: f(z, join(p, q))))

    def local(self):
        S, C, J, e, v = self.S, self.C, self.J, self.e, self.v
        one = Poly(1)
        p = lambda i: S((i,))
        self.psd('power', gram(range(4), lambda i, j: p(i+j+2)))
        self.psd('power cap', gram(range(3), lambda i, j:
                 J*C*p(i+j+2)+(C-J)*p(i+j+3)-p(i+j+4)))
        def total(i):
            return self.s0*self.n if not i else self.y*p(i)
        self.psd('power mass', gram(range(4), lambda i, j: total(i+j)))
        self.psd('power support', gram(range(3), lambda i, j:
                 J*C*total(i+j)+(C-J)*total(i+j+1)-total(i+j+2)))
        self.psd('power covariance', gram([2, 3], lambda i, j:
                 v*p(i+j)-p(i+1)*p(j+1)))
        scalars = [one, e, v, p(3), p(4), e*e, e*v, v*v]
        scalars.extend(self.raw(t, q) for t, q in self.features
                       if q and t != 'p' and not (t == 't' and len(q) == 1))
        self.psd('scalars', outer(scalars))
        self.ge('clique gap', self.h-Q(33, 125))
        for w, (l, h) in [(e, self.er), (v, self.vr)]:
            for t in [w-l, h-w, (h-w)*(w-l)]:
                self.psd('range', outer([one, e, v], t))
