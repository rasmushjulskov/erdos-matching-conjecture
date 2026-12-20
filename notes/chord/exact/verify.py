"""Verify every saved sign and reconstruct all integer parameter domains."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
from math import floor
from pathlib import Path
import sys
import time

from check import BULK, STAR, evaluate


GROUPS = {'four': BULK + STAR, 'bulk': BULK, 'star': STAR}


def rectangle_cover(rectangles):
    # The complement of a finite union of closed sets is open. It is
    # empty if its relative area is zero in this nondegenerate square.
    size = Q(1,24)
    total = Q(0)
    prior = []
    for a,b,c,d in sorted(rectangles):
        assert 0<=a<b<=size and 0<=c<d<=size
        for x,y,z in prior:
            assert x<=a or y>=d or z<=c, ("overlap",a,b,c,d,x,y,z)
        total += (b-a)*(d-c)
        prior.append((b,c,d))
    assert total == size**2, ("area",total)


def line_cover(segments):
    # Visit reciprocals in decreasing order, tracking the first unseen
    # denominator. Require every piece to account for at least one.
    n = 24
    for b,a in sorted(((b,a) for a,b in segments), reverse=True):
        assert n is not None
        assert 0 <= a <= b <= Q(1,24)
        assert b*(n-1) < 1 <= b*n and a*n <= 1, ("missing or repeated", n, a,b)
        n = a.denominator // a.numerator + 1 if a else None
    assert n is None, ("missing infinite tail",n)


def covered(kind, shapes):
    points, lines, boxes = set(), defaultdict(list), []
    for tag,*key in shapes:
        if tag == 'rect':
            boxes.append(tuple(key))
        elif tag in ('x','y'):
            i,a,b = key
            lines[tag,i].append((a,b))
        else:
            assert tag == 'point'
            k,r = key
            if k>=25:
                lines['x',r].append((Q(1,k-1),)*2)
            elif r>=24:
                lines['y',k].append((Q(1,r),)*2)
            else:
                assert (k,r) not in points
                points.add((k,r))

    rows = (4,) if kind=='four' else range(5,25)
    ranks = range(3,24)
    assert points == set(product(rows,ranks))
    required = {('y',k) for k in rows}
    if kind=='four':
        assert not boxes
    else:
        required |= {('x',r) for r in ranks}
        rectangle_cover(boxes)
    assert required == set(lines)
    for pairs in lines.values():
        line_cover(pairs)
    return len(points), sum(map(len,lines.values())), len(boxes)


def verify(kind, root, regions=()):
    start = time.perf_counter()
    group = GROUPS[kind]
    names = tuple(regions) or group
    assert set(names) <= set(group) and len(names)==len(set(names))
    total = 0
    for name in names:
        files = sorted((root / name).glob("*.wtn"))
        assert files, (root,name)
        shapes, margins, degrees = [], [], Counter()
        for i,path in enumerate(files,1):
            try:
                label,shape,gap,d = evaluate(path)
                assert label == name and gap > 0
            except Exception:
                print("REJECTED", path, flush=True)
                raise
            shapes.append(shape)
            margins.append(gap)
            degrees[d] += 1
            if i%50 == 0:
                print("progress", name, i, len(files), int(time.perf_counter()-start),flush=True)
        grid, strips, rects = covered(kind,shapes)
        assert grid+strips+rects == len(files)
        print('certified', kind, name, grid, strips, rects,
              'floor(minimum * 10^15)', floor(min(margins)*10**15),
              'degrees', dict(sorted(degrees.items())),flush=True)
        total += len(files)
    print("PASS",kind,','.join(names), total, "signs and coverage in",
          int(time.perf_counter()-start), "seconds",flush=True)
    return total


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    kind, root, *regions = sys.argv[1:]
    if kind == 'all':
        assert not regions
        for group in GROUPS:
            verify(group,Path(root)/group)
    else:
        verify(kind,Path(root),regions)
    assert not {'flint','numpy','scipy','clarabel'}.intersection(sys.modules)
