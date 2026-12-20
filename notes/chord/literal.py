"""Small rational models directly on sets, without slice or Taylor formulas."""
from functools import cached_property, cache
from itertools import combinations
from math import comb, prod

try:
    from flint import fmpq as Q
except ModuleNotFoundError:
    from fractions import Fraction as Q


def mean(values):
    return sum(values, Q(0))/len(values)


def weight(k,r):
    n = k*r-1
    a = comb(n-k+1,r)
    b = comb(n,r)
    c = comb(n-k+1,r-1)
    d = comb(n,r-1)
    return Q(a*d, a*d+(d-c)*b)


def param(k,r):
    b = weight(k,r)
    B = weight(k-1,r)
    n = k*r-1
    return dict(x=Q(1,k-1),y=Q(1,r),b=b,B=B,change=(B-b)*(n-r)/r,
                bt=weight(k,r-1),Bt=weight(k-1,r-1))


class Literal:
    """The sample is one of the pairs (X,i) with i in X."""
    def __init__(self,k,r,star):
        self.k,self.r,self.m,self.n = k,r,k-1,k*r-1
        self.par = param(k,r)
        n,b,B = self.n,self.par['b'],self.par['B']
        self.s = Q(r*(n-r),n*(n-1))
        self.rho = Q(r,n-r)
        self.X = list(combinations(range(n),r))
        self.Y = list(combinations(range(n),r-1))
        ix = {v:j for j,v in enumerate(self.Y)}
        self.rows = [(j,ix[x[:l]+x[l+1:]],i) for j,x in enumerate(self.X) for l,i in enumerate(x)]
        self.g,self.h = self.star() if star else self.synthetic()
        self.w = self.average([self.h[j] for _,j,_ in self.rows])
        self.T = [(1-B)*g+B*w for g,w in zip(self.g,self.w)]
        self.U = [(1-B-t)/(b*self.rho) for t in self.disjoint(self.T)]
        self.J = [(mean(self.h)-t)/self.rho for t in self.disjoint(self.w)]
        self.c = [w/b for w in self.linear(self.T)]
        self.countX,self.countY = [[sum(i<self.m for i in x) for x in layer]
                                   for layer in (self.X,self.Y)]
        assert all(a>=d for a,d in zip(self.c,self.c[1:]))
        assert mean(self.g)*(1-b)+mean(self.h)*b == 1-b
        assert all(self.g[i]>=self.h[j] for i,j,z in self.rows)
        self.weights = []
        for i,j,z in self.rows:
            g,h = self.g[i],self.h[j]
            self.weights.append(dict(p=1,o=1,g=g,h=h,w=h,d=1-g,v=g-h,q=1-h,t=(1-B)*g+B*h))
        self.index = {}
        for tag,counts in [('upper',self.countX),('lower',self.countY)]:
            for j in [0,1,2]:
                self.index[tag,j] = [l for l,u in enumerate(self.rows)
                                     if min(counts[u[int(tag=='lower')]],2)==j]
        self.index[None,None] = list(range(len(self.rows)))

    def star(self):
        return tuple([int(x[0]<self.m) for x in layer] for layer in (self.X,self.Y))

    def synthetic(self):
        # A non-extremal shifted pair satisfying insertion and the score
        # identity. It need not satisfy the forbidden partition condition.
        n,b = self.n,self.par['b']
        def score(v):
            return sum((n-i)**3 for i in v),sum(1<<(n-i) for i in v)
        order = sorted(range(len(self.X)),key=lambda i:score(self.X[i]),reverse=True)
        for pct in range(72,94):
            top = set(order[:len(order)*pct//100])
            g = [int(i in top) for i in range(len(order))]
            blocked = {j for i,j,z in self.rows if i not in top}
            admissible = sorted(set(range(len(self.Y)))-blocked,
                                key=lambda j:score(self.Y[j]), reverse=True)
            total = len(self.Y)*(1-b)*(1-mean(g))/b
            if len(admissible) < total or total.denominator==1:
                continue
            h = [Q(0)]*len(self.Y)
            for i,j in enumerate(admissible):
                h[j] = max(Q(0),min(Q(1),total-i))
            return g,h
        raise ArithmeticError('No fractional test')

    def average(self,values):
        r = self.r
        return [mean(values[i:i+r]) for i in range(0,len(values),r)]

    @cached_property
    def neighbors(self):
        masks = [sum(1<<i for i in x) for x in self.X]
        return [[j for j,b in enumerate(masks) if not a&b] for a in masks]

    def disjoint(self,w):
        return [mean([w[i] for i in nbr]) for nbr in self.neighbors]

    def linear(self,w):
        avg = mean(w)
        return [sum((v-avg for v,x in zip(w,self.X) if i in x), Q(0))/(len(w)*self.s)
                for i in range(self.n)]

    @cache
    def powers(self,lower,p):
        sets = self.Y if lower else self.X
        if not p:
            return [Q(1)]*len(sets)
        if len(p)==1:
            return [sum(self.c[i]**p[0] for i in x) for x in sets]
        return [u*v for u,v in zip(self.powers(lower,p[:1]),self.powers(lower,p[1:]))]

    @cache
    def feature(self,t,p,fields=(),mark=0):
        lower = t in ('o','h','q')
        vals = self.powers(lower,p)
        layer = self.Y if lower else self.X
        fields = [getattr(self,f) for f in fields]
        out = []
        for row,(i,j,z) in enumerate(self.rows):
            a = j if lower else i
            v = self.weights[row][t]*vals[a]
            if mark:
                v *= self.c[layer[a][0]]**mark
            for f in fields:
                v *= f[i]
            out.append(v)
        return out

    @cache
    def moment(self,t,p=(),fields=(),count=None,mark=0):
        v = self.feature(t,p,fields,mark)
        if count is None:
            return mean(v)
        layer = 'lower' if t in ('o','h','q') else 'upper'
        ids = self.index[layer,count]
        total = sum((v[i] for i in ids),Q(0))
        return total/(len(v) if count==2 else len(ids))

    def joint(self,features):
        data = [self.feature(t,p) for t,p in features]
        centered = [[a-v for a in w] for w in data for v in [mean(w)]]
        raw = [self.average(w) for w in centered]
        points = [self.linear(w) for w in raw]
        moved = [self.disjoint(w) for w in raw]
        def mat(u,v,c):
            return [[c*sum(a*b for a,b in zip(w,z)) for z in v] for w in u]
        self.C = mat(centered,centered,Q(1,len(self.rows)))
        # A common threshold is drawn for features on a single row.
        # Restore its conditional covariance. Distinct disjoint rows
        # below instead draw independent thresholds given the upper sets.
        B = self.par['B']
        for l,(i,j,z) in enumerate(self.rows):
            h = self.h[j]
            if not 0<h<1:
                continue
            grad = [(a,self.powers(t=='h',p)[j if t=='h' else i]*(B if t=='t' else 1))
                    for a,(t,p) in enumerate(features) if t in ('t','h')]
            for a,x in grad:
                for b,y in grad:
                    self.C[a][b] += x*y*h*(1-h)/len(self.rows)
        self.L = mat(points,points,self.s)
        self.D = mat(raw,moved,-1/(self.rho*len(self.X)))

    @cache
    def value(self,sym):
        tag,*a = sym
        if tag=='v':
            return self.s*sum(v*v for v in self.c)
        if tag=='e':
            return mean(self.g)-mean(self.h)
        if tag=='h1':
            return self.L[4][4]
        if tag in ('first','move'):
            return (self.L if tag=='first' else self.D)[a[0]][a[1]]
        if tag in ('power','top'):
            w = self.c[:self.m] if tag=='top' else self.c
            return self.s*sum(v**a[0] for v in w)
        if tag=='raw':
            return self.moment(*a)
        if tag=='field':
            return self.moment(a[0],a[2],(a[1],))
        if tag=='square':
            return self.moment(a[0],(),tuple(a[1:]))
        if tag=='bin':
            t,j,h,p,us = a
            return self.moment(t,p,us,j,h)
        if tag in ('sep','z'):
            return self.c[self.m-int(tag=='sep')]
        if tag in ('z0','z1','t0','t1','p0','p1'):
            i = int(tag[1])
            rows = [self.X,self.Y][i]
            counts = [self.countX,self.countY][i]
            vals = [self.g,self.h][i]
            density = mean([g for g,v,w in zip(vals,rows,counts) if w==int(tag[0]!='z')
                            and (tag[0]!='p' or v[0]==self.m-1)])
            return density if tag[0]=='z' else 1-density
        if tag=='anchor':
            y = mean(self.countX)
            return mean([a*(b-y) for a,b in zip(self.w,self.countX)])
        if tag=='rmean':
            # No selector field is used in the sampled identities.
            return Q(0)
        raise KeyError(sym)
