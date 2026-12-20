"""Independent, exact tests of the 41 forms of Appendix A on real families.

Enumerate placements up to permutations within each base. Compute the
label harmonic coefficients by orthogonal projection with the incidence
matrix, and the exchange forms by a direct Laplacian solve. This test
does not use the recurrence for the harmonic boundary coordinates or
the restricted-swap formulas in constructing the observed coefficients.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import comb, factorial
from pathlib import Path
import json
import sys

import numpy as np
from flint import fmpq_mat as Matrix

from slice3 import STATES, constant, degree

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'tools'))
from emc_exact import b1, evaluate, family_from_json, preset


def mask(s):
    return sum(1 << i for i in s)


def singletons(x):
    while x:
        a = x & -x
        yield a
        x -= a


@cache
def subsets(x,k):
    return tuple(map(sum,combinations(singletons(x),k)))


def rational(u):
    return Q(int(u.numerator),int(u.denominator))


def dot(A,B):
    return sum(x*y for x,y in zip(A,B))


def family(kind,r):
    n = 3*r-1
    if kind=='sums':
        q = (n*(n-1)//2+n-2)//3
        G = {x for x in combinations(range(n),r) if sum(x)<=q}
    else:
        G = preset(3,r,kind)
    assert family_from_json(3,r,[list(a) for a in sorted(G)]) == G
    H = b1(3,r,G)
    h = evaluate(3,r,len(G),len(H))
    assert h['value']<=1
    return {'g':set(map(mask,G)), 'h':set(map(mask,H))}


def placements(r,F):
    """Three labelled bases of size r-1, two ordered spares."""
    t = r-1
    n = 3*r-1
    full = (1<<n)-1
    G,H = F['g'],F['h']
    freqs, states = Counter(), Counter()
    for A in subsets(full,t):
        for B in subsets(full^A,t):
            rest = full^A^B
            for C in subsets(rest,t):
                i,j = singletons(rest^C)
                word, scores = [], []
                for X in (A,B,C):
                    h = X in H
                    u,v = (X|i in G), (X|j in G)
                    assert u>=v and v>=h
                    word.extend([h,u,v])
                    scores.append(3 if h else int(u)+int(v))
                state = ''.join(map(str,sorted(scores)))
                assert state in STATES
                states[state] += 2
                freqs[tuple(word)] += 1
                word[1::3],word[2::3] = word[2::3],word[1::3]
                freqs[tuple(word)] += 1
    N = factorial(n)//factorial(t)**3
    assert N==sum(freqs.values())==sum(states.values())
    def raw(*tests):
        ids = [3*int(key[1])+(1+int(key[2]) if key[0]=='g' else 0) for key in tests]
        return Q(sum(v for word,v in freqs.items() if all(word[i] for i in ids)),N)
    return raw,[Q(states[s],N) for s in STATES],N


def incidence(n,d):
    U = (1<<n)-1
    small, large = subsets(U,d-1),subsets(U,d)
    return Matrix([[int(i & j==i) for j in large] for i in small])


@cache
def projector(n,d):
    """Project onto the kernel of deletion using counting inner products."""
    D = incidence(n,d)
    Dt = D.transpose()
    inv = (D*Dt).inv()
    L = Dt*inv*D
    P = -L
    for i in range(P.nrows()):
        P[i,i] += 1
    assert D*P == Matrix(D.nrows(),D.ncols()) and P==P.transpose()
    trace = sum(P[i,i] for i in range(P.nrows()))
    assert trace == comb(n,d)-comb(n,d-1)
    return P,Q(int(trace),P.nrows())


def cell_counts(n,d,key,F,r):
    """For each label d-set count allowed flags by its occupancy in A,B,C."""
    points = subsets((1<<n)-1,d)
    sets = np.array(points,dtype=np.uint16)
    a = r-int(key[0]=='h')
    b = 0 if len(key)==1 else r-int(key[1]=='h')
    c = n-a-b
    second = F[key[1]] if b else {0}
    occur = [(A,B) for A in F[key[0]] for B in second if not A&B]
    length = d+1
    nums = np.zeros((length*length,len(points)),dtype=np.int64)
    for start in range(0,len(occur),256):
        block = np.array(occur[start:start+256],dtype=np.uint16)
        left = np.bitwise_count(block[:,0,None]&sets)
        right = np.bitwise_count(block[:,1,None]&sets)
        # One entry per flag and d-set.
        index = (length*left+right).astype(np.int64)*len(points)+np.arange(len(points))
        nums += np.bincount(index.ravel(),minlength=nums.size).reshape(nums.shape)
    assert nums.sum()==len(occur)*len(points)
    for i,j in product(range(length),repeat=2):
        l = d-i-j
        if i>a or j>b or l<0 or l>c:
            assert not nums[i*length+j].any()
            continue
        ways = comb(a,i)*comb(b,j)*comb(c,l)
        num,rem = divmod(ways*comb(n,a)*comb(n-a,b),len(points))
        assert not rem and num>0
        row = nums[i*length+j].tolist()
        assert sum(row)==ways*len(occur) and max(row)<=num
        yield (key,i,j),row,num,Q(ways,len(points))


def coordinates(r,d,F,ids):
    """If a slot cell J is fixed, its vector is sqrt(D_d/C(n,d))
    times the harmonic projection of E[flag | sigma(J)=label d-set].
    This follows directly by testing against a counting unit vector.
    """
    n = 3*r-1
    P,sq = projector(n,d)
    cells = {}
    for key in ('g','h','gg','gh','hh'):
        for label,row,num,mass in cell_counts(n,d,key,F,r):
            cells[label] = (row,num,mass)
    pos = {k:i for i,k in enumerate(cells)}
    R = Matrix([row for row,num,mass in cells.values()])
    S = R*P*R.transpose()
    def entry(a,b):
        return sq*rational(S[pos[a],pos[b]])/(cells[a][1]*cells[b][1])
    norms = {}
    for key in ('gg','gh','hh'):
        norms[key] = sum(mass*entry(k,k) for k,(_,_,mass) in cells.items() if k[0]==key)
    index = [(key,d,0) if len(key)==1 else (key,i,d-i) for key,i in ids]
    return [[entry(i,j) for j in index] for i in index],norms


@cache
def poisson(n,a):
    U = (1<<n)-1
    layer = subsets(U,a)
    ids = {x:i for i,x in enumerate(layer)}
    rows = []
    for A in layer:
        row = [0]*len(layer)
        for i,j in product(singletons(A),singletons(U^A)):
            row[ids[A^i^j]] -= 1
        row[ids[A]] = -sum(row)
        rows.append(row)
    lap = Matrix(rows)
    rows[0] = [1]*len(rows[0])
    return layer,lap,Matrix(rows).inv()


def exchange(r,F):
    """Compute each swap, solving the full Poisson equation on its layer."""
    n = 3*r-1
    U = (1<<n)-1
    out = {}
    for first in 'gh':
        a = r-int(first=='h')
        layer,L,R = poisson(n,a)
        count = len(layer)
        div = {A:Q(0) for A in layer}
        for second in ('h' if first=='g' else 'gh'):
            b = r-int(second=='h')
            h = Q(n-a,(n-a-b)*count*comb(n-a,b))
            freq = Counter()
            for A,B in product(F[first],F[second]):
                if A&B:
                    continue
                for i,j in product(singletons(A),singletons(U^A^B)):
                    freq[A] += 1
                    freq[A^i^j] -= 1
            for A,v in freq.items():
                div[A] += h*v

        for key,second in product('IN','gh'):
            b = r-int(second=='h')
            if key=='N':
                test = [(-sum(B in F[second] for B in subsets(U^A,b))) for A in layer]
                den = comb(n-a,b)
            elif a>=b:
                test = [sum(B in F[second] for B in subsets(A,b)) for A in layer]
                den = comb(a,b)
            else:
                test = [sum((A|i) in F[second] for i in singletons(U^A)) for A in layer]
                den = n-a
            z = sum(test)
            target = [x*count-z for x in test]
            sol = R*Matrix([[x] for x in [0]+target[1:]])
            assert L*sol == Matrix([[x] for x in target])
            assert sum(sol[i,0] for i in range(count))==0
            restricted = dot((div[A] for A in layer),(rational(sol[i,0]) for i in range(count)))
            usual = Q(sum(v for v,A in zip(target,layer) if A in F[first]),count)
            if first=='g':
                usual /= 2
            out[key+first+second] = (restricted-usual)/(den*count)
            assert out[key+first+second] <= 0
    return out


def contract(M,gram):
    assert M.shape==(len(gram),len(gram))
    return sum(dot(row,u) for row,u in zip(M,gram))


def audit(r,kind):
    F = family(kind,r)
    x = Q(1,r)
    raw,p,count = placements(r,F)
    data = json.loads((ROOT/'notes/chord/exact/weights3.json').read_text())
    assert len(data)==41
    C,R,excess = constant(x)
    total = {k:contract(M,[[a*b for b in p] for a in p]) for k,M in C.items()}
    for key in data:
        if key[0] in 'IN':
            total[key] = Q(0)
    assert dot(p,excess)==evaluate(3,r,len(F['g']),len(F['h']))['value']-1
    for ab in ('gg','gh','hh'):
        left = 'g00' if ab[0]=='g' else 'h0'
        right = 'g11' if ab[1]=='g' else 'h1'
        assert total['K'+ab]==raw(left)*raw(right)-raw(left,right)
        assert total['F'+ab]==raw(left)*raw(right)-raw(right)
        assert total['Q'+ab]==raw(left,right)**2-raw(left,right)
        for k in data:
            if k.startswith(ab+'.'):
                t = k[3:]
                assert total[k]==raw(left,right)*raw(t)-raw(left,right,t)
    for k,t in [('same','g01'),('spare','g10')]:
        assert total[k]==raw('g00')**2-raw('g00',t)
    for d in range(1,r+1):
        block,star,ids = degree(x,d,last=d==r)
        gram,observed = coordinates(r,d,F,ids)
        for key in data:
            v = contract(block[key],gram)
            if key[0]=='Q':
                assert v==observed[key[1:]],(r,d,kind,key,v,observed[key[1:]])
            total[key] += v
    direct = exchange(r,F)
    for k in data:
        v = total[k]
        assert isinstance(v,Q)
        if k[0]=='Q':
            assert v<=0,(r,kind,k,v)
        else:
            assert v==direct.get(k,0),(r,kind,k,v,direct.get(k,0))
    if kind=='star':
        assert all(total[k]==0 for k in data)
    print('PASS rank', r,kind,'sizes',len(F['g']),len(F['h']),'placements',count,
          'strict exchanges',sum(v<0 for v in direct.values()))
    return count


def main():
    if not __debug__:
        raise RuntimeError('Assertions required')
    sizes = [int(x) for x in sys.argv[1:]] or [3,4]
    assert set(sizes) <= {3,4}
    count = sum(audit(r,k) for r in sizes for k in ('sums','star','frankl:2','hm','chm','clique'))
    print('PASS',count,'labelled placements and direct tests of all 41 forms')


if __name__ == '__main__':
    main()
