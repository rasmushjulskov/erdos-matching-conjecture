"""Recompute the nontrivial identities using literal sets and exact rationals."""
from fractions import Fraction
from itertools import product
from math import prod
from literal import Literal, Q, mean
from algebra import Scalar
from four_row import FourMarked
from marked import Marked
from sampling import arrays


class Capture:
    """Retain the entries before taking signed combinations for the bands."""
    def __init__(self):
        self.bands = {}
        self.pooled_states = set()
        super().__init__('medium')
        assert self.pooled_states==set('wvdhq')

    def band(self, name, C, L, D, Q2=None):
        self.bands[name] = C,L,D,Q2
        super().band(name,C,L,D,Q2)

    def bins(self):
        stored = self.residual_bin
        def capture(t,p,us):
            self.pooled_states.add(t)
            return stored(t,p,us)
        self.residual_bin = capture
        super().bins()
        self.residual_bin = stored


class Four(Capture,FourMarked):
    pass


class General(Capture,Marked):
    pass


def rational(z):
    if isinstance(z,Fraction):
        return Q(z.numerator,z.denominator)
    assert not isinstance(z,float)
    return Q(z)


def bands(m,s):
    X = s.X
    r = s.r
    n = len(X)
    def center(w):
        a = mean(w)
        return [v-a for v in w]
    vectors = [s.g,s.w]+[[int(c==i) for c in s.countX] for i in [0,1]]
    c = [center(w) for w in vectors]
    l = [s.linear(w) for w in c]
    op = [[-a/s.rho for a in s.disjoint(w)] for w in c]
    def dot(u,v):
        return sum(a*b for a,b in zip(u,v))
    for kind in ('base','anchor'):
        cov,lin,move,sq = m.bands[kind]
        for i,j in product(range(len(cov)),repeat=2):
            var = dot(c[i],c[j])/n
            if i==j==1:
                h = mean(s.h)
                ceiling = Q((r-1)*(s.n-r),r*(s.n-r+1))*h*(1-h)
                assert ceiling >= var
                var = ceiling
            yield (kind,'cov',i,j),cov[i][j],var
            yield (kind,'lin',i,j),lin[i][j],s.s*dot(l[i],l[j])
            yield (kind,'move',i,j),move[i][j],dot(c[i],op[j])/n
            if sq:
                yield (kind,'square',i,j),sq[i][j],dot(op[i],op[j])/n
    _,lin,_,_ = m.bands['joint']
    for i,j in product(range(len(lin)),repeat=2):
        yield ('joint lin',i,j),lin[i][j],s.L[i+3][j+3]


def budgets(m,s):
    n,r = s.n,s.r
    b,B = s.par['b'],s.par['B']
    for is_marked in (True,False):
        labels = range(s.m) if is_marked else range(s.m,n)
        weights = []
        for i in labels:
            missing = []
            for layer,counts,accept in [(s.X,s.countX,s.g),(s.Y,s.countY,s.h)]:
                missing.append(mean([(1-a)*int(i in row and count>=2)
                                     for row,count,a in zip(layer,counts,accept)]))
            weights.append((1-B)*missing[0]/b+B*(n-r)*missing[1]/(b*(n-r+1)))
        for j in range(5):
            z = sum(w*s.c[i]**j for i,w in zip(labels,weights))
            if is_marked:
                yield ('mark budget',j),m.mark_budget(j),z
            else:
                yield ('exterior budget',j),m.exterior_budget(j),z if j else z/r


def items(m,s):
    yield from bands(m,s)
    yield from budgets(m,s)
    for i,j in product(range(len(m.features)),repeat=2):
        yield ('joint covariance',i,j),m.JC[i][j],s.C[i][j]
        yield ('joint move',i,j),m.JD[i][j],s.D[i][j]
    for t in 'powghvdt':
        for p in arrays(8):
            yield ('raw',t,p),m.raw(t,p),s.moment(t,p)
        for f in ['U','J']:
            for p in arrays(4):
                yield ('field',t,f,p),m.field(t,f,p),s.moment(t,p,(f,))
    for t in 'powghqvd':
        for j in (0,1):
            for h in range(5 if j else 1):
                for p in arrays(4-h):
                    yield ('bin',t,j,h,p),m.term(t,j,h,p),s.moment(t,p,(),j,h)
            for h in range(3 if j else 1):
                for p in arrays(2-h):
                    for us in [('U',),('J',),('U','J'),('U','U'),('J','J')]:
                        if len(us)==2 and (p or h):
                            continue
                        yield ('mixed',t,j,h,p,us),m.term(t,j,h,p,us),s.moment(t,p,us,j,h)
        for p in arrays(4):
            yield ('pooled',t,p),m.residual_bin(t,p,()),s.moment(t,p,(),2)
    for p in [(),(1,),(1,1),(2,)]:
        w = s.feature('h',p,('U',))
        for d in (1,2,3):
            value = s.r*mean([a*s.c[z]**d for a,(i,j,z) in zip(w,s.rows)])
            yield ('deleted field',p,d),m.insert_field(p,d),value
    for use in (False,True):
        for p in arrays(2 if use else 4):
            w = s.feature('w',p,('U',) if use else ())
            for a,b in [(1,0),(2,0),(3,0),(2,1)]:
                if use and sum(p)+a+b>3:
                    continue
                total = Q(0)
                for wt,(i,j,z) in zip(w,s.rows):
                    if wt:
                        total += wt*sum(s.c[l]**a*s.c[z]**b-s.c[l]**b*s.c[z]**a for l in s.X[i])
                yield ('boundary',use,p,a,b),m.difference(use,a,b,p),total/len(s.rows)
    for j in (0,1):
        layer,counts,accept = [(s.X,s.countX,s.g),(s.Y,s.countY,s.h)][j]
        exterior = range(s.m,s.n)
        u = [mean([a for X,t,a in zip(layer,counts,accept) if not t and i in X]) for i in exterior]
        tau = [mean([(1-a)*int(i in X) for X,t,a in zip(layer,counts,accept) if t==1])
               for i in exterior]
        for d in range(5):
            def agg(z):
                return sum(s.c[i]**d*a for i,a in zip(exterior,z))/(1 if d else s.r)
            yield ('exterior',j,d),m.exterior_link(j,d),s.s*agg(u)
            yield ('singleton',j,d),m.single_hit(j,d),agg(tau)
    for i in range(7):
        a,b = s.c[:s.m],s.c[s.m:]
        yield ('top',i),m.top(i),s.s*sum(v**i for v in a)
        yield ('tail',i),m.tail(i),s.s*sum(v**i for v in b)/(1 if i else s.r)


def check(k,r,star):
    m = Four() if k==4 else General()
    s = Literal(k,r,star)
    s.joint(m.features)
    required = list(items(m,s))
    scalars = m.graph.evaluate(s.par,rational)
    unknowns = [s.value(sym) for sym in m.symbols]
    def get(x):
        if isinstance(x,dict):
            return sum(get(a)*prod(unknowns[i] for i in mon) for mon,a in x.items())
        if isinstance(x,Scalar):
            return scalars[x.i]
        return rational(x)
    for key,expr,want in required:
        got = get(expr)
        if got!=want:
            raise ArithmeticError((k,r,star,key,got,want))
    for key,expr in m.constraints['equal']:
        assert not get(expr), (key,get(expr))
    if (k,r)==(4,3):
        if star:
            old = 1-get(m.D)-get(m.E)
            assert old==Q(5,33) and s.moment('o',(),(),2)==Q(3,55)
        else:
            mu = mean(s.T)
            old = mean([(v-mu)**2 for v in s.feature('t',())])
            assert old==Q(947255263,5645593800) and s.C[3][3]==Q(1903210151,11291187600)
    print('literal',k,r,'star' if star else 'fractional',len(s.X),len(s.Y),
          'coefficients',len(set(s.c)),'identities',len(required)+len(m.constraints['equal']))
    for f in [s.value,s.moment,s.feature,s.powers]:
        f.cache_clear()
    return len(required)+len(m.constraints['equal'])


def run():
    if not __debug__:
        raise RuntimeError('Assertions required')
    total = sum(check(k,r,star) for k,r in [(4,3),(5,3),(4,4)] for star in (True,False))
    print('PASS literal rational comparisons',total)


if __name__ == '__main__':
    run()
