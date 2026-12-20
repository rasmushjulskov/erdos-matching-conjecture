"""Reconstruct the first three degrees of Appendix A over Z[r-3]."""
from itertools import combinations_with_replacement, permutations, product
from math import comb, prod

from univariate import RF, common, determinant, negative, plus, positive, times, weights


PAIRS = ('gg','gh','hh')
TESTS = {'gg': ('g00','h0','h2','g20'),
         'gh': ('g00','h0','h1','h2','g11','g21'),
         'hh': ('h0','h2','g00','g20')}


def constants(w):
    types = [s for s in combinations_with_replacement(range(4),3)
             if not (s[2]==3 and s[0]>=1 and s[1]>=2)]
    j = types.index((0,3,3))
    assert len(types)==15

    def raw(state,*events):
        def hit(e):
            a = row[int(e[1])]
            return a==3 if e[0]=='h' else a > (int(e[2]) ^ order)
        total = 0
        for row,order in product(permutations(state),[0,1]):
            total += all(hit(e) for e in events)
        return total

    # 12(5r-2) times the excess. The ray from 033 is also scaled
    # by its positive excess, harmless for signs.
    excess = []
    for i,t in enumerate(types):
        g,h = raw(t,'g00')-12,raw(t,'h0')
        p = (13*g+10*h,5*g+4*h)
        if t==(2,2,2):
            assert p==(0,0)
        else:
            positive(p if i==j else negative(p))
        excess.append(p)

    def mean(*events):
        v = [raw(t,*events) for t in types]
        return [plus(times(excess[j],(u,)),
                     negative(times(excess[i],(v[j],))) if i!=j else ())
                for i,u in enumerate(v)]

    single = {'g':mean('g00'),'h':mean('h0')}
    pair = {}
    forms = []
    mass = mean()
    def corr(key,x,y,z):
        forms.append((w[key],x,y))
        forms.append((negative(w[key]),z,mass))

    for ab in PAIRS:
        a,b = ab
        left = 'g00' if a=='g' else 'h0'
        right = 'g11' if b=='g' else 'h1'
        val = pair[ab] = pair[b+a] = mean(left,right)
        corr('F'+ab,single[a],single[b],single[b])
        corr('K'+ab,single[a],single[b],val)
        corr('Q'+ab,val,val,val)
        for test in TESTS[ab]:
            corr(ab+'.'+test,val,single[test[0]],mean(left,right,test))
    for label,test in [('same','g01'),('spare','g10')]:
        corr(label,single['g'],single['g'],mean('g00',test))
    for a,b,c in product('gh', repeat=3):
        difference = [plus(x,negative(y)) for x,y in zip(single[c],pair[a+c])]
        forms.append((w['W'+a+b+c],pair[a+b],difference))

    zeros = {(0,0,3),(1,1,3),(2,2,2)}
    count = 0
    for i,l in combinations_with_replacement(range(15),2):
        v = ()
        for f,u,z in forms:
            v = plus(v,times(f,plus(times(u[i],z[l]),times(u[l],z[i]))))
        if types[i] in zeros and types[l] in zeros:
            assert not v
        else:
            positive(v)
            count += 1
    assert count==114
    print('PASS 114 positive constant entries and six zeros')


def falling(a,d):
    return prod((a-i for i in range(d)),start=RF(1))


def divide(a,b,d):
    for i in range(d):
        a = a/(b-i)
    return a


def degree(w,d):
    r = RF((3,1))
    n = 3*r-1
    ranks = {'g':r, 'h':r-1}
    K, P = {}, {}
    for f,a in ranks.items():
        K[f] = (-1)**d*divide(falling(a,d),n-a,d)
        P[f] = divide(divide(falling(a,d)*falling(n-d+1,d),n,d),n-a,d)

    ids = [('g',0),('h',0)] + [(ab,i) for ab in PAIRS for i in range(d+1)
                             if ab=='gh' or 2*i<=d]
    size = len(ids)
    assert size == (6 if d==1 else 9)
    w = {k:RF(a) for k,a in w.items()}

    def form(coords):
        z = {a:RF(coords[i]) for i,a in enumerate('gh')}
        pair, gradient = {}, {}
        value = RF(0)
        for ab in PAIRS:
            a,b = ab
            A,B = ranks[a],ranks[b]
            C = n-A-B
            value += z[a]*z[b]*(w['F'+ab]*P[b]+w['K'+ab]*P[a]*K[b])
            u = {}
            for i in range(d+1):
                key = ab, i if a!=b else min(i,d-i)
                u[i,d-i] = RF(coords[ids.index(key)])
            for l in reversed(range(d)):
                for i in range(l+1):
                    j = l-i
                    u[i,j] = -((A-i)*u[i+1,j]+(B-j)*u[i,j+1])/(C-d+l+1)
            norm = RF(0)
            for (i,j),v in u.items():
                m = d-i-j
                term = comb(d,i)*comb(d-i,j)*falling(A,i)*falling(B,j)*falling(C,m)
                norm += divide(term*v*v,n,d)
            value += w['Q'+ab]*norm
            pair[ab] = u[d,0]
            pair[b+a] = u[0,d]
            gradient[ab] = (n-A)*(u[d,0]-u[d-1,0])/(n-d+1)
            gradient[b+a] = (n-B)*(u[0,d]-u[0,d-1])/(n-d+1)

            for test in TESTS[ab]:
                h = test[0]
                i,j = ((1,0),(0,1),(0,0))[int(test[1])]
                at = u[d*i,d*j]
                if h=='g':
                    extra = int(test[2])
                    i1,j1 = (int(extra==0 and a=='g'),int(extra==1 and b=='g'))
                    at = ((r-d)*at + d*u[(d-1)*i+i1,(d-1)*j+j1])/r
                value += w[ab+'.'+test]*P[h]*z[h]*at

        same = 1 - d*(n-d+1)/r/(n-r)
        cross = (-1)**(d-1)*divide(falling(r-1,d-1),n-r,d-1)
        spare = ((r-d)*K['g']+d*cross)/r
        value += z['g']*z['g']*P['g']*(same*w['same']+spare*w['spare'])
        for a,b,c in product('gh',repeat=3):
            value += w['W'+a+b+c]*P[a]*pair[a+b]*(K[c]*z[c]-pair[a+c])
        bal = {'g': z['g']/2-gradient['gh'], 'h':z['h']-gradient['hg']-gradient['hh']}
        for a,b in product('gh',repeat=2):
            value += z[b]*bal[a]*(P[a]*K[b]*w['N'+a+b]-P[max(a,b)]*w['I'+a+b])
        return value

    def kernel(ab,i):
        A = ranks[ab[0]]
        if len(ab)==1:
            mu = 1-(n-A)*(n-A-1)/n/(n-1)
            g = (n-1)*(1-mu)/(n-2)
            return g if d==1 else 1-mu-2*g
        B = ranks[ab[1]]
        mu = 2*A*B/n/(n-1)
        g,h = (B-(n-1)*mu)/(n-2),(A-(n-1)*mu)/(n-2)
        return i*g+(d-i)*h if d==1 else int(i==1)-mu-i*g-(d-i)*h

    # Polarize, clearing a single positive common denominator.
    basis = [[int(i==j) for i in range(size)] for j in range(size)]
    diag = [form(u) for u in basis]
    mat = [[form([a+b for a,b in zip(u,v)])-diag[i]-diag[j]
            for j,v in enumerate(basis[:i+1])] for i,u in enumerate(basis)]
    n0,f = common([p for row in mat for p in row])
    matrix = [[mat[max(i,j)][min(i,j)].extend(n0,f) for j in range(size)]
              for i in range(size)]
    kernel = [kernel(*key) for key in ids]
    positive(kernel[0].p if d==1 else negative(kernel[0].p))
    for row in matrix:
        assert not sum(RF(a)*b for a,b in zip(row,kernel)).p
    for i in range(1,size):
        positive(determinant([row[1:i+1] for row in matrix[1:i+1]]))
    print('PASS degree',d,'star kernel and',size-1,'positive leading minors')


def run():
    w = weights()
    constants(w)
    degree(w,1)
    degree(w,2)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    run()
