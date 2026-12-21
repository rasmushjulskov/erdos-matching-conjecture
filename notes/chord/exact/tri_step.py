"""Replay the three-row moment certificates by either arithmetic method.

This entry point uses the 'four' system because the two sets of
inequalities, including all printed constants and endpoint rules, agree.
Only k and the derived parameters are different.
"""
from fractions import Fraction as Q
from math import ceil, floor
from pathlib import Path
import sys
import time

from check import BULK, STAR, system, at_point, on_line, Ring, weights, validate, test
from verify import line_cover
from tri_scalar import check, point3


def integer(f, name, rank, line):
    s,caps,C,V = system(name,'four')
    if rank:
        d=n=0
        ratio=Q(1)
        p = at_point(3,rank)
        assert p == point3(rank)
        def params(R):
            return {k:R(u) for k,u in p.items()}
    else:
        a,h,ratio,d,n = line
        def params(R):
            return on_line(R,'y',3,a,h*ratio)
    gram = weights(s,f.read(),1,d,ratio)
    for degree in ([0] if rank else [n,n+2,n+4,n+6]):
        R = Ring(1,degree)
        try:
            values = s.graph.evaluate(params(R),R)
            validate(s.model,values,C,V)
        except ArithmeticError:
            continue
        gap = test(s,values,gram,caps,1,d,degree)
        if gap>0:
            return gap
    raise ArithmeticError(f.name)


def flint(f, name, rank, line):
    from standalone import system, factors, rational_point, Segment, interval
    s = system(name,'four')
    if rank:
        return rational_point(s,3,rank,factors(f,s,0,1))
    a,h,ratio,d,n = line
    return interval(s,Segment('y',3,a,h),ratio,d,n,factors(f,s,d,1,ratio))


def verify(root, arithmetic, names):
    if not __debug__:
        raise RuntimeError("Assertions required")
    check()
    begin = time.perf_counter()
    if arithmetic=='flint':
        from flint import ctx
        ctx.prec = 160
    method = {'flint':flint, 'integer':integer}[arithmetic]
    total = 0
    assert len(set(names))==len(names)
    for name in names:
        assert name in BULK+STAR
        grid, parts, gaps = [], [], []
        for path in sorted((root / name).glob('*.wtn')):
            with path.open('rb') as f:
                fmt,kind,label,*args = f.readline(512).decode('ascii').split()
                assert fmt=='chord1' and label==name
                line, rank = None, None
                if kind=='point':
                    k,rank = map(int,args)
                    assert k==3 and rank>=3
                    if rank<24:
                        grid.append(rank)
                    else:
                        parts.append((Q(1,rank),)*2)
                else:
                    assert kind=='line'
                    axis,k,a,h,z,d,n = args
                    assert axis=='y' and k=='3'
                    a,h,z,d,n = line = Q(a),Q(h),Q(z),int(d),int(n)
                    assert 0<z<=1 and h>0 and 0<=a-h and a+h<=Q(1,24)
                    assert 0<=d<n<=20
                    parts.append((a-h*z,a+h*z))
                value = method(f,name,rank,line)
                assert value>0
                gaps.append(Q(int(value.numerator),int(value.denominator)))
        assert sorted(grid)==list(range(3,24))
        if arithmetic=='integer':
            line_cover(parts)
        else:
            start = 24
            for a,b in sorted(parts,key=lambda p:-p[1]):
                assert start==ceil(1/b) and a*start<=1
                start = 1+floor(1/a) if a else None
            assert start is None
        margin = floor(min(gaps)*10**15)
        total += len(gaps)
        print('checked',arithmetic,name,len(grid),len(parts),'margin x 10^15',margin,flush=True)
    assert not {'numpy','scipy','clarabel'}.intersection(sys.modules)
    if arithmetic=='integer':
        assert 'flint' not in sys.modules
    print('PASS',arithmetic,','.join(names),total,'three-row signs and coverage in',
          round(time.perf_counter()-begin,1),'seconds',flush=True)


if __name__ == '__main__':
    method, root, *names = sys.argv[1:]
    verify(Path(root),method,names or BULK+STAR)
