"""Cross-check the compressed Schur calculation by exact finite linear algebra."""
from fractions import Fraction as F
from itertools import product
from math import comb
from flint import fmpq_mat as M, fmpq as Q

from cert3 import build
from fixed3 import Quad
from polys import Rat
from slice3 import degree,ratio
from tail3 import tail, mats


def rat(t):
    if isinstance(t,Quad):
        assert not t.b
        t=t.a
    if isinstance(t,Rat):
        assert max(t.deg())<=0
        return t(Q(0))
    if isinstance(t,F):
        return Q(t.numerator,t.denominator)
    assert type(t) in (int,Q)
    return Q(t)


def cells(s,d):
    for i in range(min(s[0],d)+1):
        for j in range(min(s[1],d-i)+1):
            if d-i-j<=s[2]:
                yield (i,j,d-i-j)


def basis(s,d):
    """Use literal deletion and symmetry rows instead of a recurrence."""
    pts=list(cells(s,d))
    idx={x:i for i,x in enumerate(pts)}
    rows=[]
    for a in cells(s,d-1):
        row=[0]*len(pts)
        for i in range(3):
            b=list(a)
            b[i]+=1
            if tuple(b) in idx:
                row[idx[tuple(b)]]=s[i]-a[i]
        rows.append(row)
    if s[0]==s[1]:
        for i,j,k in pts:
            if i>=j: continue
            row=[0]*len(pts)
            row[idx[i,j,k]],row[idx[j,i,k]]=1,-1
            rows.append(row)
    R,rank=M(rows).rref()
    piv=[next(j for j in range(len(pts)) if R[i,j]) for i in range(rank)]
    free=[j for j in range(len(pts)) if j not in piv]
    V=M(len(pts),len(free))
    for j,u in enumerate(free):
        V[u,j]=1
        for i,t in enumerate(piv):
            V[t,j]=-R[i,u]
    assert M(rows)*V==M(len(rows),len(free))
    E=M(len(pts),len(pts))
    for i,(a,b,c) in enumerate(pts):
        E[i,i]=Q(comb(s[0],a)*comb(s[1],b)*comb(s[2],c),comb(sum(s),d))
    return idx,V,V.transpose()*E*V


def gram_test(r,d):
    n=3*r-1
    x,y,z=Q(1,r),Q(d,r),Q(1,d)
    u=Q((-1)**d*comb(r,d),comb(2*r-1,d))
    q=(1-y)*(2-y)/2
    Quad.delta=Rat(q)
    S=Quad(0,1)
    G=mats(x,y,z,u,S)
    pg=Q(comb(r,d)*comb(n-d+1,d),comb(n,d)*comb(n-r,d))
    for ab,A in G.items():
        a,b=[r-int(l=='h') for l in ab]
        c=n-a-b
        idx,V,E=basis((a,b,c),d)
        def entry(i,j):
            cell=(i,j,d-i-j)
            return [V[idx[cell],k] if cell in idx else Q(0) for k in range(V.ncols())]
        def mark(t,f,g):
            return [Q(n-t,n-d+1)*(v+Q(t-d+1,n-t)*w) for v,w in zip(f,g)]
        p0,p1,p2=entry(d,0),entry(0,d),entry(0,0)
        t0=mark(a,entry(d-1,0),p0)
        t1=mark(b,entry(0,d-1),p1)
        if a==b:
            Z=M([p0,p2,t0])
            scales=[S if a<r else 1,S if c<r else 1,1]
        else:
            Z=M([p0,p1,p2,t0,t1])
            scales=[1,S,1,1,1]
        U=(Z*E.inv()*Z.transpose())*pg
        for i,j in product(range(len(A)),repeat=2):
            if d==r and (isinstance(scales[i],Quad) or isinstance(scales[j],Quad)):
                continue
            assert rat(U[i,j]*scales[i]*scales[j]-A[i][j])==0,(r,d,ab,i,j)


def schur_test(r,d,W):
    x=F(1,r)
    A,_,ids=degree(x,d,d==r)
    weights={k:v(Q(1,r)) for k,v in W.items()}
    T=M(len(ids),len(ids))
    for k,w in weights.items():
        T+=M([[rat(v) for v in row] for row in A[k]])*w
    n=3*r-1
    pg=Q(comb(r,d)*comb(n-d+1,d),comb(n,d)*comb(n-r,d))
    u=Q((-1)**d*comb(r,d),comb(2*r-1,d))
    delta=Q((r-d)*(2*r-d),2*r*r)
    Quad.delta=Rat(delta)
    s=Quad(0,1)
    H=tail(weights,Q(1,r),Q(d,r),Q(1,d),u,s)
    R=M(6,len(ids))
    for j,(t,k) in enumerate(ids):
        if t=='g': R[0,j]=1
        if t=='h': R[1,j]=1
        if t=='gh' and k==d: R[3,j]=1
        if t=='gh' and k==0: R[4,j]=1
        if t=='hh' and k==0: R[5,j]=1
        if t=='gg':
            if d<r and k==0: R[2,j]=1
            if d==r:
                # The last constraint on C^(d-1) determines u(A^d).
                # Evaluate its coefficient by direct harmonic deletion.
                idx,V,E=basis((r,r,r-1),d)
                P=M([[V[idx[i,d-i,0],l] for l in range(V.ncols())] for i in range(1,d//2+1)])
                h=M([[V[idx[d,0,0],l] for l in range(V.ncols())]])
                R[2,j]=(h*P.inv())[0,k-1]
    sel=[0,2,3] if d==r else list(range(6))
    R=M([[R[i,j] for j in range(R.ncols())] for i in sel])
    scale=[1,s,1,1,s,s]
    B=M([[rat(H[i][j]*scale[i]*scale[j])*pg for j in sel] for i in sel])
    assert (R*T.inv()*R.transpose()).inv()==B,(r,d)


def run(top=10):
    W=build()[0]
    count=0
    for r in range(3,top+1):
        for d in range(3,r+1):
            gram_test(r,d)
            schur_test(r,d,W)
            count+=1
    print('Exact independent Gram and full-matrix Schur checks:',count,'(rank,degree) pairs')


if __name__=='__main__':
    run()
