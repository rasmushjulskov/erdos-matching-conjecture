"""Exact three-row certificate. The search scripts and SDP solver are dispensable."""
from itertools import combinations_with_replacement
from functools import lru_cache

from polys import Q,Rat,X,ldl,positive,solve_linear
from slice3 import STATES,SUPPORT,degree,constant,ratio
from tail3 import SKIP,tail

# Free coordinates are (a+3b/r)/1000. The remaining 19 coordinates are
# fixed by the star equalities below. These integers are untrusted hints.
HINT = [
 ('Fgh',35527,-12029),('Kgh',30175,9578),('spare',10883,-1500),
 ('gg.g00',-8476,-1199),('gg.h0',2979,4049),('gh.g00',-13081,13839),
 ('gh.h1',-18967,5035),('gh.h2',4792,1971),('gh.g11',-38349,12726),
 ('hh.h0',-11749,2762),('hh.g00',-35391,19463),('Wghg',15489,14883),
 ('Wghh',6584,579),('Whgh',-31457,34487),('Whhg',26607,-36624),
 ('Whhh',4499,1729),('Ngg',3238,8408),('Igh',16,3064),
 ('Ngh',12271,-12061),('Ihg',27342,-14746),('Nhg',1166,-1030),
 ('Nhh',16,21437)]
RIGHT=Q(1,3)
STARFACE=('003','113','222')


def combine(M,w):
    return sum(A*w[k] for k,A in M.items() if k in w)


def cone(C,R,i,j):
    k=STATES.index('033')
    return C[i,j]+(R[k,i]*C[k,j] if i!=k else 0)+(C[i,k]*R[k,j] if j!=k else 0)+(
        R[k,i]*C[k,k]*R[k,j] if i!=k and j!=k else 0)


@lru_cache(None)
def build():
    C,R,score=constant(X)
    deg=[degree(X,d) for d in (1,2)]
    keys=[k for k in deg[0][0] if k not in SKIP and not k.startswith('J')]
    rows=[]
    for a,b in combinations_with_replacement(STARFACE,2):
        i,j=STATES.index(a),STATES.index(b)
        rows.append({k:cone(M,R,i,j) for k,M in C.items()})
    for M,st,ids in deg:
        E={k:A@st for k,A in M.items()}
        for i in range(len(ids)):
            rows.append({k:u[i] for k,u in E.items()})
    w={k:(a+3*b*X)/1000 for k,a,b in HINT}
    free=[k for k in keys if k not in w]
    equations=[rows[i] for i in range(len(rows)) if i not in (5,7)]
    A=[[e.get(k,0) for k in free] for e in equations]
    b=[-sum(v*e.get(k,0) for k,v in w.items()) for e in equations]
    w.update(zip(free,solve_linear(A,b)))
    for row in rows:
        assert not sum(v*row.get(k,0) for k,v in w.items())
    return w,C,R,score,deg


def low():
    w,C,R,score,deg=build()
    assert len(w)==41
    leaves=[]
    for k,v in w.items():
        leaves.append(positive(Rat(v.b),RIGHT))
        if k[0] in 'QIN':
            leaves.append(positive(v,RIGHT))
    print('All denominators and 11 inequality weights positive')
    for s,t in zip(STATES,score):
        if s=='222':
            assert not t
        else:
            positive(t if s=='033' else -t, RIGHT)
    C0=combine(C,w)
    count=0
    for i,j in combinations_with_replacement(range(len(STATES)),2):
        q=cone(C0,R,i,j)
        if STATES[i] in STARFACE and STATES[j] in STARFACE:
            assert not q
        else:
            leaves.append(positive(q,RIGHT))
            count+=1
    print('Constant cone:',count,'strictly positive entries and 6 exact zeros')
    for i,(M,st,ids) in enumerate(deg,1):
        A=combine(M,w)
        assert not any(A@st)
        positive(st[0] if i==1 else -st[0], RIGHT)
        pp=ldl(A[1:,1:])
        leaves.extend(positive(t,RIGHT) for t in pp)
        print('Degree',i,'kernel contains star,',len(pp),'strictly positive pivots')
    print('Maximum Descartes leaves',max(leaves))
    return w


if __name__=='__main__':
    w=low()
    print('Degrees',[(k,v.deg()) for k,v in w.items() if v.b.degree()])
