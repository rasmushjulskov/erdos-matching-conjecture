"""Six-dimensional Schur reduction for all d >= 3 in the three-row proof.

x=1/r, y=d/r, z=1/d, u=(-1)^d (r)_d/(2r-1)_d, s=sqrt((1-y)(1-y/2)).
Only scalar operations are used to support exact interval evaluation.
"""
from itertools import product

SKIP = ('gg.g01','gh.g01','gh.g10','gh.g20')


def mats(x,y,z,u,s):
    t = 1-x
    delta = (1-y)*(2-y)/2
    xi = (1+x-y)*(2-x-y)/((1+x)*(2-x))
    # Columns for symmetric pairs are (U,C,M). For the mixed pair they
    # are (U_A,U_B,C,M_A,M_B). U columns are retained by the Schur step.
    a = z*(1-y+x)*(2-x-y)/(2*(3-y))
    b = 2*z/((3-y)*(2-x))
    def mark(i,j,h):
        return u*(1-i*j*z/(h*(3-y)))
    g = (a/(t*t)+mark(2-x,2-x,t))/2
    h = (t*b/(1+x)+mark(2,2,1+x))/2
    c = mark(2-x,2,1)
    return {
     'gg': [[(1+u)/2,s*u,u/2],
            [s*u,1,-s*u/t],
            [u/2,-s*u/t,g]],
     'gh': [[1,s*u,u,0,u],[s*u,1,s*u,s*u,0],[u,s*u,1,-t*u,-u],
            [0,s*u,-t*u,a,c],[u,0,-u,c,b]],
     'hh': [[(1+delta*u)/2,s*u,s*u/2],
            [s*u,xi,-u*t/(1+x)],
            [s*u/2,-u*t/(1+x),h]]
    }


def tail(w,x,y,z,u,s,return_parts=False):
    """Minimum of the form given z_g, z_h, W_gg, W_gh, W_hg and W_hh."""
    val = lambda name: w.get(name,0)
    delta = (1-y)*(2-y)/2
    beta = 1-delta
    G = mats(x,y,z,u,s)
    g,h = 'gh'
    Z = {g:0,h:1}
    W = {'gg':2,'gh':3,'hg':4,'hh':5}
    p = {g:1,h:s}
    D = [[0 for _ in range(6)] for i in range(6)]
    def add(i,j,v):
        if i==j:
            D[i][j] += v
        else:
            D[i][j] += v/2
            D[j][i] += v/2
    for ab in G:
        a,b = ab
        add(Z[a], Z[b], (1 if a==b else s)*val('F'+ab)+p[a]*p[b]*u*val('K'+ab))
    add(0,0,val('same')*(1-y*(3-y)/(2-x))+val('spare')*u*(1-y*(3-y)))
    for a,b,c in product('gh', repeat=3):
        q = val('W'+a+b+c)
        add(W[a+b],Z[c],q*p[a]*p[c]*u)
        add(W[a+b],W[a+c],-q)

    # Linear coefficient multiplying the marked-pair vector for each z.
    L = {
     'gg': [[val('gg.g00'),s*val('gg.h0')],
            [s*val('gg.g20'),val('gg.h2')],[0,0]],
     'gh': [[val('gh.g00'),s*val('gh.h0')],[s*val('gh.g11'),val('gh.h1')],
            [val('gh.g21'),s*val('gh.h2')],[0,0],[beta*val('gh.g11'),0]],
     'hh': [[s*val('hh.g00'),val('hh.h0')],[val('hh.g20'),s*val('hh.h2')],
            [beta*val('hh.g00'),0]]
    }
    for a,b in product('gh',repeat=2):
        coeff = (1 if a==b else s)*val('I'+a+b)-p[a]*p[b]*u*val('N'+a+b)
        add(Z[a],Z[b],-coeff/(2 if a==g else 1))
        for ab,ii,jj in ([('gh',0,3)] if a==g else [('gh',1,4),('hh',0,2)]):
            L[ab][ii][Z[b]] += coeff
            L[ab][jj][Z[b]] -= p[a]*coeff
    if return_parts:
        return D,L,G
    for ab,gram in G.items():
        weight = val('Q'+ab)
        ix = [2] if ab=='gg' else [5] if ab=='hh' else [3,4]
        m = len(ix)
        n = len(gram)
        if m==1:
            inv = [[1/gram[0][0]]]
        else:
            b = s*u
            v = 1/(1-delta*u*u)
            inv = [[v,-v*b],[-v*b,v]]
        # Remove the retained coordinates before computing the residual Gram.
        T = [[sum(inv[i][j]*gram[j][l] for j in range(m))
              for l in range(m,n)] for i in range(m)]
        B = [[gram[i][j]-sum(gram[i][l]*T[l][j-m] for l in range(m))
              for j in range(m,n)] for i in range(m,n)]
        A = L[ab]
        for i,k in enumerate(ix):
            for j,l in enumerate(ix):
                D[k][l] += weight*inv[i][j]
            for j in range(2):
                add(k,j,A[i][j]+sum(T[i][l-m]*A[l][j] for l in range(m,n)))
        for i,j in ((0,0),(0,1),(1,1)):
            v = sum(A[l][i]*B[l-m][q-m]*A[q][j] for l in range(m,n)
                    for q in range(m,n)) / (4*weight)
            D[i][j] -= v
            if i!=j:
                D[j][i] -= v
    return D
