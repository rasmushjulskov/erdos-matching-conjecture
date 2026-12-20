"""A direct signed polynomial expansion, with an absolute residual bound."""
from fractions import Fraction as Q
from functools import cache

from dyadic import SCALE, powers
from grams import F


@cache
def products(dim, d, g):
    factors, inputs = powers(dim, 2*d), powers(dim, g)
    terms = powers(dim, 2*d+g)
    index = {p: j for j,p in enumerate(terms)}
    return len(terms), [[index[i+u,j+v] for u,v in inputs] for i,j in factors]


def test(s, values, gram, caps, dim, d, g):
    """Return a positive rational margin only when the sign is strict."""
    count, add = products(dim,d,g)
    rows = [[(j,w) for j,w in enumerate(v) if w] for v in gram]
    norm = [sum(map(abs,v)) for v in gram]
    ids = {i for _,_,i in s.indices}
    data = {i: [(l,a) for l,a in enumerate(values[i].a) if a] for i in ids}
    rem = 0
    columns = [[0]*count for _ in range(s.ncols)]
    for i,j,k in s.indices:
        rem += norm[i]*caps[j]*values[k].error
        col = columns[j]
        coeff = data[k]
        for m, z in rows[i]:
            offset = add[m]
            for l, b in coeff:
                col[offset[l]] += z*b

    # Uniformly negative coefficient of v permits its proven lower bound.
    v = s.lookup[(s.model.ids[('v',)],)]
    denom = 16 if s.model.region == 'low' and 'V' in s.model.options else 1000
    const = [denom*z for z in columns[0]]
    if columns[v][0]+sum(map(abs,columns[v][1:])) < 0:
        const = [z+t for z,t in zip(const,columns[v])]
        columns[v] = []
    abs_cost = sum(b*sum(map(abs,col)) for b,col in zip(caps[1:],columns[1:]))
    upper = const[0] + sum(map(abs,const[1:])) + denom*(rem + abs_cost)
    return Q(-upper,denom*F*F*SCALE)
