"""Reconstruct the weights by varying five ordinary functions at the two-centre star.

Work in Q(1/r). No d-set position arrays or pair harmonic basis is used.
"""
from functools import cache
from itertools import combinations_with_replacement, product
from math import comb, prod

from cert3 import HINT, STARFACE, cone
from polys import Q, Rat, X, solve_linear
from slice3 import AB, STATES, constant

R = 1/X
N = 3*R-1
SIZE = dict(g=R, h=R-1)
COUNTS = range(3)
PAIR = [(i,j) for i in COUNTS for j in range(3-i)]


def fall(n,d):
    return prod((n-i for i in range(d)), start=Rat(1))


def law(n,k,count):
    """Distribution of the number of marked labels in a k-subset."""
    return tuple(comb(count,i)*fall(k,i)*fall(n-k,count-i)/fall(n,count)
                 for i in range(count+1))


@cache
def single(a):
    return law(N,SIZE[a],2)


@cache
def other(a,b,i):
    return law(N-SIZE[a],SIZE[b],2-i)


@cache
def probability(a,b,i,j):
    return single(a)[i]*other(a,b,i)[j]


def avg(w,f):
    return sum(t*f[i] for i,t in enumerate(w))


def dot(a,f,g):
    return sum(w*u*v for w,u,v in zip(single(a),f,g))


def nested(A,B,i,f):
    if A==B:
        return f[i]
    if A+1==B:
        return avg(law(N-A,1,2-i),f[i:])
    return avg(law(A,B,i),f)


def values(f,q):
    """Constants and raw means do not vary. Compute the quadratic parts."""
    forms = {}
    q['hg'] = {(i,j):q['gh'][j,i] for i,j in PAIR}
    K, W = {}, {}
    for a,b in product('gh', repeat=2):
        K[a+b] = [avg(other(a,b,i), f[b]) for i in COUNTS]
        W[a+b] = [avg(other(a,b,i), [q[a+b][i,j] for j in range(3-i)]) for i in COUNTS]
    for ab in AB:
        a,b = ab
        forms['F'+ab] = dot(a,f[a],[nested(SIZE[a],SIZE[b],i,f[b]) for i in COUNTS])
        forms['K'+ab] = dot(a,f[a],K[ab])
        forms['Q'+ab] = sum(probability(a,b,i,j)*q[ab][i,j]**2 for i,j in PAIR)
    for name,l in [('same',R-1),('spare',Rat(1))]:
        forms[name] = sum(single('g')[i]*f['g'][i]*p*t*f['g'][j+k]
            for i in COUNTS for j,p in enumerate(law(R,l,i))
            for k,t in enumerate(law(N-R,R-l,2-i)))
    for a,b,c in product('gh',repeat=3):
        forms['W'+a+b+c] = dot(a,W[a+b],[v-w for v,w in zip(K[a+c],W[a+c])])
    for ab in AB:
        a,b = ab
        A,B = SIZE[a], SIZE[b]
        C = N-A-B
        for i,j in PAIR:
            k = 2-i-j
            tests = {'h0':nested(A,R-1,i,f['h']), 'h2':nested(C,R-1,k,f['h'])}
            if ab=='gh':
                tests['h1'] = f['h'][j]
                tests['g11'] = avg(law(C,1,k), f['g'][j:])
                tests['g21'] = f['g'][k]
            else:
                tests['g20'] = (avg(law(A,1,i),f['g'][k:]) if ab=='gg'
                                else nested(C,R,k,f['g']))
            tests['g00'] = f['g'][i] if a=='g' else avg(law(C,1,k),f['g'][i:])
            for name,v in tests.items():
                key = ab+'.'+name
                forms[key] = forms.get(key,0) + probability(a,b,i,j)*q[ab][i,j]*v
    for a,b in product('gh',repeat=2):
        A = SIZE[a]
        u = [nested(A,SIZE[b],i,f[b]) for i in COUNTS]
        for tag,test in [('I',u),('N',[-v for v in K[a+b]])]:
            mean = avg(single(a),test)
            slope = [Rat(0),(mean-test[0])/(2*A),(test[2]-mean)/(2*(N-A)),Rat(0)]
            z = -dot(a,f[a],[v-mean for v in test])/(2 if a=='g' else 1)
            for l in ('h' if a=='g' else 'gh'):
                C = N-A-SIZE[l]
                for i,j in PAIR:
                    k = 2-i-j
                    D = i*(C-k)*slope[i]-(A-i)*k*slope[i+1]
                    z += probability(a,l,i,j)*q[a+l][i,j]*(N-A)*D/C
            forms[tag+a+b] = z
    assert len(forms)==41
    return forms


def vary(key, target, sign):
    f = {a:[Rat(0),Rat(1),Rat(1)] for a in 'gh'}
    q = {ab:{ij:Rat(int(ij==(1,1))) for ij in PAIR} for ab in AB}
    if len(key)==1:
        p = single(key)[target]
        for i in COUNTS:
            f[key][i] += sign*(int(i==target)-p)
    else:
        def seen(ij):
            return int(ij==target or (key!='gh' and ij[::-1]==target))
        p = sum(probability(*key,*ij)*seen(ij) for ij in PAIR)
        for ij in PAIR:
            q[key][ij] += sign*(seen(ij)-p)
    return values(f,q)


def gradients():
    for key in ('g','h',*AB):
        targets = ([1,2] if len(key)==1 else
                   [(i,j) for i,j in PAIR if i+j and (key=='gh' or i<=j)])
        for target in targets:
            p,m = [vary(key,target,s) for s in (1,-1)]
            yield {k:(p[k]-m[k])/2 for k in p}


def rebuild():
    C, change, _ = constant(X)
    rows = []
    for a,b in combinations_with_replacement(STARFACE,2):
        i,j = STATES.index(a),STATES.index(b)
        rows.append({k:cone(M,change,i,j) for k,M in C.items()})
    rows.extend(gradients())
    assert len(rows)==21
    w = {k:(a+3*b*X)/1000 for k,a,b in HINT}
    free = sorted(k for k in rows[-1] if k not in w)
    assert len(free)==19
    equations = [e for i,e in enumerate(rows) if i not in (5,7)]
    A = [[e.get(k,0) for k in free] for e in equations]
    b = [-sum(v*e.get(k,0) for k,v in w.items()) for e in equations]
    w.update(zip(free,solve_linear(A,b)))
    for e in rows:
        assert not sum(v*e.get(k,0) for k,v in w.items())
    print('PASS 41 weights from six constant and fifteen first variation equations')
    return w


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    from cert3 import build
    assert rebuild()==build()[0]
    print('PASS identical to the slot calculation as rational functions')
