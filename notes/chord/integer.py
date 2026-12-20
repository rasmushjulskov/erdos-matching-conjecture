"""Dyadic factors and exact integer-polynomial certificates.

The only ball computations before the integer sign test are construction of
the input enclosure and outward rounding to dyadic intervals. All proposed
factor entries may be rounded arbitrarily, as long as each block really is
a Gram matrix. This provides a second check on the floating-hint pipeline.
"""
from fractions import Fraction as Q
from time import perf_counter

from flint import arb, fmpz, fmpz_mat, fmpz_poly

from bounds import Bounds, validate


BITS = 56
F = 1 << BITS
P = 1 << 78


def terms(d,dim):
    if dim == 1:
        return [(i,0) for i in range(d+1)]
    assert dim == 2
    return [(i,n-i) for n in range(d+1) for i in range(n,-1,-1)]


def polynomial(values,indices):
    assert len(indices) == len(values)
    row = [0]*(1+max(indices))
    for j,w in zip(indices,values):
        row[j] = w
    return fmpz_poly(row)


def matrix_weights(s,factors,degree,dim,stride):
    """Integer coefficients with common denominator F^2."""
    def values(a):
        return a.tolist() if hasattr(a,'tolist') else a
    src = terms(degree,dim)
    dst = terms(2*degree,dim)
    at = [i+stride*j for i,j in src]
    pos = [i+stride*j for i,j in dst]
    ids = {w:k for k,w in enumerate(dst)}
    eq,positive,*matrix = factors
    eq,positive,matrix = iter(eq),iter(positive),iter(matrix)
    out = []
    for _,row,n in s.blocks:
        assert row == len(out)
        if n == 0:
            out.append(polynomial([round(x*F**2) for x in values(next(eq))],at))
        elif n == 1:
            w = polynomial([round(x*F) for x in values(next(positive))],at)
            out.append(w*w)
        else:
            block = values(next(matrix))
            assert len(block)==len(src) and all(len(a)==n for a in block)
            factors = [fmpz_mat([[round(x*F) for x in r] for r in a]) for a in block]
            products = [fmpz_mat(n,n) for _ in dst]
            transpose = [a.transpose() for a in factors]
            for i,(u,v) in enumerate(src):
                for j,(k,l) in enumerate(src[:i+1]):
                    ix = ids[u+k,v+l]
                    m = factors[i]*transpose[j]
                    products[ix] += m if i==j else m+m.transpose()
            for i in range(n):
                for j in range(i+1):
                    w = polynomial([a[i,j] for a in products],pos)
                    out.append(w if i==j else 2*w)
    assert len(out) == s.nrows
    return out


def up(x):
    v = x.upper().ceil().unique_fmpz()
    if v is None or v<0:
        raise ArithmeticError('integer enclosure')
    return v


def box(coefficients,tail,at):
    """A polynomial with coefficient denominator P and an L1 error budget."""
    w,err = [],tail*P
    for v in coefficients:
        a = v*P
        c = a.mid().floor().unique_fmpz()
        if c is None:
            raise ArithmeticError('nonfinite coefficient')
        w.append(c)
        err += abs(a-c)
    return polynomial(w,at),up(err)


def cost(s,coeffs,error,factors,degree,order,dim,profile=False):
    """Upper bound on a unit cube and at each of its concentric half widths."""
    def enclose(i):
        return coeffs[0][i]+arb(0,1)*(error[i]+sum(abs(row[i]) for row in coeffs[1:]))
    validate(s.model,enclose)
    assert len(coeffs)==len(terms(order-1,dim)) and order>degree>=0
    stride = 2*degree+order
    at = [i+stride*j for i,j in terms(order-1,dim)]
    t = [perf_counter()]
    weights = matrix_weights(s,factors,degree,dim,stride)
    t.append(perf_counter())
    coeff = {k:box([row[k] for row in coeffs],error[k],at) for k in {v[2] for v in s.indices}}
    t.append(perf_counter())
    bounds = Bounds(s.model).all()
    rem = [fmpz(0) for _ in weights]
    residual = [fmpz_poly() for _ in bounds]
    for i,j,k in s.indices:
        v,e = coeff[k]
        residual[j] += weights[i]*v
        rem[i] += bounds[j]*e
    t.append(perf_counter())

    # Coefficient counts are less than stride in every coordinate.
    # Hence each univariate power below decodes without any collision.
    count = stride**dim
    assert all(len(poly)<=count for poly in residual)
    ulp = sum(e*sum(abs(a) for a in w.coeffs()) for w,e in zip(weights,rem) if e)
    t.append(perf_counter())
    v = s.lookup[(s.model.ids[('v',)],)]
    bound = 16 if s.model.region=='low' and 'V' in s.model.options else 1000
    r = residual[v].coeffs()
    if r and r[0]+sum(abs(x) for x in r[1:]) < 0:
        const = bound*residual[0]+residual[v]
        residual[v] = fmpz_poly()
    else:
        const = bound*residual[0]
    h = [fmpz(0) for _ in range(count)]
    for j,poly in enumerate(residual[1:],1):
        for i,c in enumerate(poly.coeffs()):
            h[i] += bounds[j]*abs(c)
    h = [bound*x for x in h]
    for i,c in enumerate(const.coeffs()):
        h[i] += abs(c) if i else c
    h[0] += bound*ulp
    t.append(perf_counter())
    denom = P*F**2*bound
    if profile:
        print('integer',[round(b-a,3) for a,b in zip(t,t[1:])],'uncertainty',float(ulp)/P/F**2)
    def rate(a,b):
        # Return exact rational cost at radius (2^-a,2^-b).
        w = sum(c << (stride-a*(i%stride)-b*(i//stride)) for i,c in enumerate(h) if c)
        return Q(int(w),denom<<stride)
    return rate(0,0),rate(1,0),rate(0,1),rate(1,1)


def point_check(s,par,factors):
    from fixed import ball
    coefs=s.graph.evaluate({k:ball(v) for k,v in par.items()},ball)
    z=[factors[0][:,None],factors[1][:,None]]+[a[None,:,:] for a in factors[2:]]
    q=cost(s,[coefs],[arb(0)]*len(coefs),z,0,1,1)[0]
    if q>=0:
        raise ArithmeticError(q)
    return -q


def line_check(s,seg,factors,degree,order):
    vals=seg.expand(s.graph,order)
    coeffs=[[v[d] for v in vals]for d in range(order+1)]
    return cost(s,coeffs,[arb(0)]*len(vals),factors,degree,order+1,1)
