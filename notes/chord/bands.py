"""Cover integer reciprocals by rigorous intervals or single points."""
from fractions import Fraction as Q
from math import ceil, floor
import sys
import time
from flint import ctx

from fixed import make, point
from grid import BULK, limits, one
from lines import fit
from segments import Segment


def integers(left, right):
    assert 0 <= left <= right and right > 0
    return ceil(1/right), floor(1/left) if left else None


def cover(eng, axis, other, start=24, deg=7, region=None, method=fit, fixed=one, parameters=point):
    """Cover 1/j for every integer j >= start. The stack stores j intervals."""
    region = region or eng.system.model.region
    pending = [(start, None, None, 0)]
    visited = []
    lowest = float('inf')
    trials = 0
    while pending:
        a, b, warm, depth = pending.pop()
        assert a >= start and (b is None or b >= a)
        if depth > 34:
            raise ArithmeticError(('excessive depth', region, axis, other, a, b))
        if b is not None and b-a <= 1:
            for j in range(a, b+1):
                k, r = (j+1, other) if axis == 'x' else (other, j)
                warm, kind, margin = fixed(eng, parameters(k, r), [warm])
                visited.append((j, j))
                trials += 1
                lowest = min(lowest, margin)
                print('point', region, axis, other, j, kind, '%.9g' % margin, flush=True)
            continue
        left, right = Q(1, b) if b else Q(0), Q(1, a)
        m, h = (left+right)/2, (right-left)/2
        # Avoid expensive expansions across very wide initial bands.
        if h > (Q(1, 150) if axis == 'x' else Q(1, 80)):
            j = floor(1/m)
            pending.extend([(a, j, warm, depth+1), (j+1, b, warm, depth+1)])
            continue
        seg = Segment(axis, other, m, h)
        trials += 1
        fraction = Q(0)
        try:
            fraction, margin, seed, kind, _ = method(eng, seg, deg, warm)
        except ArithmeticError as error:
            print('split', region, axis, other, a, b, error, flush=True)
            seed = warm
        if fraction:
            u, v = integers(m-h*fraction, m+h*fraction)
            if v is None or u <= v:
                assert a <= u and (b is None or v is not None and v <= b)
                visited.append((u, v))
                lowest = min(lowest, margin)
                print('interval', region, axis, other, a, b, fraction, u, v,
                      kind, '%.9g' % margin, flush=True)
                if a < u:
                    pending.append((a, u-1, seed, depth+1))
                if v is not None and (b is None or v < b):
                    pending.append((v+1, b, seed, depth+1))
                continue
        j = floor(1/m)
        pending.extend([(a, j, seed, depth+1), (j+1, b, seed, depth+1)])
    end = start
    for a, b in sorted(visited):
        if a != end:
            raise ArithmeticError(('coverage', a, end))
        end = None if b is None else b+1
    if end is not None or not lowest > 0:
        raise ArithmeticError(('incomplete', end, lowest))
    return len(visited), trials, lowest


def run(engines, axis, start, stop, cut, deg):
    t = time.perf_counter()
    for other in range(start, stop+1):
        for name, engine in engines.items():
            n, tries, gap = cover(engine, axis, other, cut, deg, name)
            print('line', name, axis, other, cut, n, tries, '%.9g' % gap,
                  round(time.perf_counter()-t, 2), flush=True)


if __name__ == '__main__':
    ctx.prec = 128
    regions = sys.argv[1].split(',') if sys.argv[1] != 'bulk' else BULK
    engines = {name: make(name, 'core', limits=limits(name)) for name in regions}
    run(engines, sys.argv[2], *map(int, sys.argv[3:7]))
