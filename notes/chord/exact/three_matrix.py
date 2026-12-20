"""Alternative assembly of the six-variable matrix of Appendix A.

Coordinates are Zg, Zh, Vgg, Vgh, Vhg, Vhh. The first directions
in each pair's Gram matrix are the retained projections.
"""
from itertools import product


def gram(ab,x,y,z,u,s):
    t = 1-x
    a,b = [1 if i=='g' else t for i in ab]
    c = {'gg':t,'gh':1,'hh':1+x}[ab]
    p,q = [1 if i=='g' else s for i in ab]
    rest = s if ab=='gg' else 1
    normC = ((1+x-y)*(2-x-y)/((1+x)*(2-x))) if ab=='hh' else 1

    def marked_norm(A,B,tag):
        # For a lower group cancel (1-y)(1-y/2) before evaluation.
        arg = (1-y+x)*(2-x-y) if tag=='g' else 2
        return z*arg*B/(c*(3-y)*(3-2*x-A))

    va = marked_norm(a,b,ab[0])
    vb = marked_norm(b,a,ab[1])
    cross = u*(1-z*(3-x-a)*(3-x-b)/(c*(3-y)))
    ca = -u*rest*b/c
    cb = -u*rest*a/c
    if ab!='gh':
        # The directions are (e_A+e_B)/2, C, (m_A+m_B)/2.
        return [[(1+u*p*p)/2, u*rest*p, u*p/2],
                [u*rest*p,normC,ca],
                [u*p/2,ca,(va+cross)/2]]
    return [[1,u*p*q,u*rest*p,0,u*p],
            [u*p*q,1,u*rest*q,u*q,0],
            [u*rest*p,u*rest*q,normC,ca,cb],
            [0,u*q,ca,va,cross],
            [u*p,0,cb,cross,vb]]


def matrix(w,x,y,z,u,s):
    M = [[0]*6 for _ in range(6)]
    single = {'g':0,'h':1}
    pair = {'gg':2,'gh':3,'hg':4,'hh':5}
    p = {'g':1,'h':s}

    def term(i,j,c):
        if i==j:
            M[i][i] += c
        else:
            M[i][j] += c/2
            M[j][i] += c/2

    def nested(a,b):
        return 1 if a==b else s

    def disjoint(a,b):
        return u*p[a]*p[b]

    for a,b in ('gg','gh','hh'):
        term(single[a],single[b],nested(a,b)*w['F'+a+b]+disjoint(a,b)*w['K'+a+b])
    term(0,0,(1-y*(3-y)/(2-x))*w['same']+u*(1-y*(3-y))*w['spare'])
    for a,b,c in product('gh', repeat=3):
        q = w['W'+a+b+c]
        term(pair[a+b],single[c],q*disjoint(a,c))
        term(pair[a+b],pair[a+c],-q)

    # Linear coefficient for each of the retained and free directions.
    beta = y*(3-y)/2
    L = {
      'gg': [[w['gg.g00'],s*w['gg.h0']],
             [s*w['gg.g20'],w['gg.h2']], [0,0]],
      'gh': [[w['gh.g00'],s*w['gh.h0']], [s*w['gh.g11'],w['gh.h1']],
             [w['gh.g21'],s*w['gh.h2']], [0,0], [beta*w['gh.g11'],0]],
      'hh': [[s*w['hh.g00'],w['hh.h0']], [w['hh.g20'],s*w['hh.h2']],
             [beta*w['hh.g00'],0]]}
    for a,b in product('gh',repeat=2):
        amount = w['I'+a+b]*nested(a,b) - w['N'+a+b]*disjoint(a,b)
        i,j = single[a],single[b]
        term(i,j,-amount/(2 if a=='g' else 1))
        for key,row,mark in ([('gh',0,3)] if a=='g' else [('gh',1,4),('hh',0,2)]):
            L[key][row][j] += amount
            L[key][mark][j] -= p[a]*amount

    for key in ('gg','gh','hh'):
        A = gram(key,x,y,z,u,s)
        rows = [3,4] if key=='gh' else [pair[key]]
        n = len(rows)
        if n==1:
            inv = [[1/A[0][0]]]
        else:
            h = 1/(1-(1-y)*(2-y)*u*u/2)
            inv = [[h,-s*u*h],[-s*u*h,h]]

        # Schur complement, with retained coordinates first.
        free = range(n,len(A))
        W = [[sum(inv[i][j]*A[j][r] for j in range(n)) for r in free]
             for i in range(n)]
        residual = [[A[r][v]-sum(A[r][j]*W[j][v-n] for j in range(n)) for v in free]
                    for r in free]
        sigma = w['Q'+key]
        for i,k in enumerate(rows):
            for j,l in enumerate(rows):
                M[k][l] += sigma*inv[i][j]
            for j in range(2):
                term(k,j,L[key][i][j]+sum(W[i][t-n]*L[key][t][j] for t in free))
        for i,j in product(range(2),repeat=2):
            h = sum(L[key][a][i]*residual[a-n][b-n]*L[key][b][j]
                    for a in free for b in free)
            M[i][j] -= h/(4*sigma)
    return M
