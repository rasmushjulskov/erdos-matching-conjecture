"""Replay the 31 scalar inequalities used in PencilPrice.

Both the sign order and the formula for a four-by-four determinant use
the common positive two-by-two pivot checked by the Lean proof.
"""
from fractions import Fraction as Q
from math import floor
from pathlib import Path
import re

from pencil import TABLE, DEN, chart, pencil, cubic, leading, lower


def pivot(H):
    # The matrix order in the paper is L, Q1, Q2, 1.
    l,i,j = H[0][:3]
    a,b = H[1][1:3]
    c = H[2][2]
    d = a*c-b*b

    def diag(x,y):
        return c*x*x-2*b*x*y+a*y*y

    out = [a,d,d*l-diag(i,j)]
    if len(H)==4:
        k,f,g,h = H[3]
        cross = c*i*f-b*(i*g+j*f)+a*j*g
        out.append(d*(l*h-k*k)-h*diag(i,j)-l*diag(f,g)+2*k*cross+(i*g-j*f)*(i*g-j*f))
    return out


def endpoint(values, point):
    out = []
    scalars,(M,U,V,W),_ = values
    out.extend(pivot(U)[:2])
    out.extend([M[0][0],M[0][0]*M[1][1]-M[0][1]*M[0][1]])
    for H in U,V,W:
        parts = pivot(H)
        out.extend(parts[2:])
        if point:
            order = (1,2,0,3)[:len(H)]
            assert parts==leading(tuple(tuple(H[i][j] for j in order) for i in order))
    out.extend(scalars)
    assert len(out)==12
    return out


def tests(p,point=False,table=TABLE):
    a,b,c,d = [pencil(p,Q(i,3),table) for i in range(4)]
    return endpoint(a,point)+endpoint(d,point)+list(cubic(a[2],b[2],c[2],d[2]))


def read_table():
    root = Path(__file__).resolve().parents[3] / 'src' / 'Erdos1020General'
    code = (root / 'PencilTable.lean').read_text()
    inputs = []
    for line in code.split('def table (')[1].split('structure SymLine')[0].splitlines():
        for name,params in re.findall(r'((?:rangeE|e)ntry) q z ([-0-9() ]+)',line):
            row = [int(x) for x in re.findall(r'-?\d+',params)]
            if name=='entry':
                assert len(row)==4
                inputs.append(row)
            else:
                assert len(row)==6
                inputs.extend([row[:3]+[0], row[3:]+[0]])
    assert tuple(zip(*inputs,strict=True))==TABLE and DEN==2000
    assert code.split('def table (')[0].count('/2000')==3
    return tuple(zip(*inputs,strict=True))


def main():
    table = read_table()
    print('PASS 60 integers from PencilTable')
    counts,low = {},{}
    for kind,key,p in chart():
        vals = list(map(lower,tests(p,kind=='grid',table)))
        assert len(vals)==31
        if min(vals)<=0:
            raise ArithmeticError((kind,key,vals.index(min(vals)),min(vals)))
        low[kind] = min(low.get(kind,Q(100)),min(vals))
        counts[kind] = counts.get(kind,0)+1
    assert counts=={'grid':462,'x':21,'y':22,'corner':1}
    for kind,n in counts.items():
        print(kind,n,'lower bound x 10^12',floor(low[kind]*10**12))
    assert min(low.values())>Q(1,10**6)
    print('PASS 15,686 inequalities, 462 exact points, 43 intervals, one square')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    main()
