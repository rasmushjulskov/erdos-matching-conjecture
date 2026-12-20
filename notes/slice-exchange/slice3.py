"""Linear forms for the finite three-row problem. x denotes 1/r.

The degree-d variables are values of harmonic position arrays on d-sets.
Scalars are floats, fractions, or rational functions of x. Rows are indexed
by the number of good spares, with 3 used for membership of the lower layer.
"""
from functools import lru_cache
from fractions import Fraction as F
from itertools import product, permutations, combinations_with_replacement
from math import comb, prod
import numpy as np

STATES = [''.join(map(str,x)) for x in combinations_with_replacement(range(4),3)
          if x[2] < 3 or x[0]==0 or x[1]<2]
SUPPORT = ('003','033','113','222')
AB = ('gg','gh','hh')
LAYERS = ('g','h')
# The disjoint pair uses rows 0,1. The first upper row takes spare 0 and
# the second takes spare 1. A third flag gives a mean for its inner product.
TESTS = {
 'gg': ['g00','h0','h2','g01','g20'],
 'gh': ['g00','h0','h1','h2','g11','g21','g01','g10','g20'],
 'hh': ['h0','h2','g00','g20'],
}
EXTRAS = ('gg.g01','gg.g20','gh.g01','gh.g10','gh.g20','same','spare')


def flags(ab):
    return [s+str(i)+(str(i) if s=='g' else '') for i,s in enumerate(ab)]


@lru_cache(None)
def law(test):
    def value(x,rev,tag):
        if tag[0]=='h':
            return x[int(tag[1])]==3
        return x[int(tag[1])] > (int(tag[2]) ^ rev)
    return tuple(F(sum(all(value(x,rev,i) for i in test)
                       for x in permutations(map(int,state)) for rev in (0,1)),12)
                 for state in STATES)


def outer(x,y):
    return np.outer(x,y)


def sym(A):
    return (A + A.T) / 2


def mul(x,a):
    return np.multiply(x,a)


def falling(x,n,d):
    return prod((n-i*x for i in range(d)),start=1+0*x)


def ratio(x,a,b,d):
    return falling(x,a,d)/falling(x,b,d)


def constant(x):
    """d=0 forms on the original coordinates and change of cone generators."""
    one = 1+0*x
    v = lambda tags: np.array([one*a.numerator/a.denominator for a in law(tuple(tags))])
    mu = {ab:v(flags(ab)) for ab in (*LAYERS,*AB)}
    mu['hg'] = mu['gh']
    U = np.array([one]*len(STATES))
    def corr(a,b,raw):
        return sym(outer(mu[a],mu[b]) - outer(raw,U))
    M = {f'F{ab}':corr(ab[0],ab[1],mu[ab[1]]) for ab in AB}
    M.update({f'K{ab}':corr(ab[0],ab[1],mu[ab]) for ab in AB})
    M['same'] = corr('g','g',v(['g00','g01']))
    M['spare'] = corr('g','g',v(['g00','g10']))
    for ab in AB:
        for t in TESTS[ab]:
            M[ab+'.'+t] = corr(ab,t[0],v(flags(ab)+[t]))
        M['Q'+ab] = corr(ab,ab,mu[ab])
    for a,b,c in product(LAYERS,repeat=3):
        M['W'+a+b+c] = sym(outer(mu[a+b], mu[c]-mu[a+c]))
    score = mu['g'] + mul(mu['h'],(4-2*x)/(5-2*x)) - U
    ix = STATES.index('033')
    R = np.identity(len(STATES),dtype=U.dtype)
    for i in range(len(STATES)):
        if i!=ix:
            R[ix,i] = -score[i]/score[ix]
    return M,R,score


def degree(x,d,last=False):
    """Return all degree-d blocks and the centre-pair vector if d=1,2.

    last means d=r, with no lower-layer harmonic and degenerate boundaries.
    For d<r independence coordinates are the boundary where C is empty.
    """
    one = 1+0*x
    n = 3-x
    s = {'g':one, 'h':one-x}
    ids = [('g',0)] + ([] if last else [('h',0)])
    for ab in AB:
        for i in range(d+1):
            if ab[0]==ab[1] and i>d-i: continue
            if last and i==0: continue
            ids.append((ab,i))
    E = mul(np.eye(len(ids),dtype=np.array([one]).dtype),one)
    zero = E[0]*0
    V = dict(zip(ids,E))
    z = {a:V.get((a,0),zero) for a in LAYERS}
    P = {a:ratio(x,s[a],n,d)*ratio(x,n-(d-1)*x,n-s[a],d) for a in LAYERS}
    if last:
        P['h'] = one*0
    K = {a:(-1)**d*ratio(x,s[a],n-s[a],d) for a in LAYERS}
    def pair(a,b,c=1):
        return mul(sym(outer(a,b)),c)
    M = {}
    grad,w = {},{}
    for a,b in AB:
        M['F'+a+b] = pair(z[a],z[b],P[b])
        M['K'+a+b] = pair(z[a],z[b],P[a]*K[b])
    M['same'] = mul(M['Fgg'],1-d*x*(n-(d-1)*x)/(n-1))
    # G's two positions have one common slot. The marked d-subset
    # either contains that slot or lies wholly outside the other row.
    p1 = (-1)**(d-1)*ratio(x,1-x,n-1,d-1)
    M['spare'] = mul(M['Fgg'],(1-d*x)*K['g']+d*x*p1)
    for ab in AB:
        a,b = ab
        A,B = s[a],s[b]
        C = n-A-B
        u = {}
        for i in range(d+1):
            j = d-i
            u[i,j] = V.get((ab,i if a!=b else min(i,j)),zero)
        # When C has just d-1 slots, impose the one remaining harmonic
        # relation on the boundary, eliminating the two symmetric endpoints.
        def extend():
            for e in range(1,d+1):
                for i in range(d-e+1):
                    j = d-e-i
                    if last and ab=='gg' and e==d:
                        continue
                    u[i,j] = -(mul(u[i+1,j],A-i*x)+mul(u[i,j+1],B-j*x))/(C-(e-1)*x)
        extend()
        if last and ab=='gg':
            # If one gives both endpoints value 1, the coefficient at
            # (1,0) is (-1)^(d-1) (A-x)_(d-1) / C_(d-1).
            u[d,0] = u[0,d] = mul(u[1,0],(-1)**d)
            extend()
            u[0,0] = zero
        w[a+b] = u[d,0]
        w[b+a] = u[0,d]
        grad[a+b] = mul(u[d,0]-u[d-1,0],(n-A)/(n-(d-1)*x))
        grad[b+a] = mul(u[0,d]-u[0,d-1],(n-B)/(n-(d-1)*x))
        M['Q'+ab] = sum(pair(v,v, comb(d,i)*comb(d-i,j)*falling(x,A,i)*falling(x,B,j)*
                            falling(x,C,d-i-j)/falling(x,n,d)) for (i,j),v in u.items())
        for test in TESTS[ab]:
            j = int(test[1])
            base = [(1,0),(0,1),(0,0)][j]
            v = u[d*base[0],d*base[1]]
            if test[0]=='g':
                slot = int(test[2])
                extra = [(1,0),(0,1)][slot] if ab[slot]=='g' else (0,0)
                v = mul(v,1-d*x) + mul(u[(d-1)*base[0]+extra[0],(d-1)*base[1]+extra[1]],d*x)
            M[ab+'.'+test] = pair(z[test[0]],v,P[test[0]])
    for a,b,c in product(LAYERS,repeat=3):
        M['W'+a+b+c] = pair(w[a+b],mul(z[c],K[c])-w[a+c],P[a])
    for a,b in product(LAYERS,repeat=2):
        delta = mul(z[a],one/2)-grad['gh'] if a=='g' else z[a]-grad['hg']-grad['hh']
        M['I'+a+b] = pair(z[b],delta,-P[max(a,b)])
        M['J'+a+b] = M['I'+a+b] if d==1 else mul(M['I'+a+b],0)
        M['N'+a+b] = pair(z[b],delta,P[a]*K[b])
    star = None
    if d in (1,2):
        def at(ab,i):
            A=s[ab[0]]
            B=s[ab[1]] if len(ab)==2 else None
            if B is None:
                mu = 1-(n-A)*(n-A-x)/(n*(n-x))
                g = (n-x)*(1-mu)/(n-2*x)
                return g if d==1 else 1-mu-2*g
            mu = 2*A*B/(n*(n-x))
            ga,gb = (B-(n-x)*mu)/(n-2*x), (A-(n-x)*mu)/(n-2*x)
            if d==1:
                return ga if i else gb
            return (1 if i==1 else 0)-mu-i*ga-(2-i)*gb
        star = np.array([at(ab,i) for ab,i in ids])
    return M,star,ids
