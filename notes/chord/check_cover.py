"""Audit parameter coverage from the detailed replay transcript.

Checks the union independently of the recursion. Strict arithmetic signs
still need the original certificate checks, which generate the transcript.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import ceil, floor
import sys


BULK = ('low', 'high', 'middle', 'far')
MARKED = ('small', 'medium', 'large')


def end(s):
    return None if s == 'None' else int(s)


def grid(data, regions, rows=range(5,25)):
    entries = {}
    for words in data:
        if words[0] == 'pass' and words[3] in regions:
            _, k, r, name, _, margin = words
            key = int(k), int(r), name
            assert key not in entries and Q(margin) > 0
            entries[key] = Q(margin)
    keys = set(product(rows, range(3, 24), regions))
    assert set(entries) == keys, (keys-entries.keys(), entries.keys()-keys)
    print('grid', len(entries), 'minimum', float(min(entries.values())))


def lines(data, regions, axis, start, stop):
    pieces = defaultdict(list)
    margins = []
    for words in data:
        if words[0] not in ('point', 'interval') or words[1] not in regions or words[2]!=axis:
            continue
        key = words[1], int(words[3])
        if not start <= key[1] <= stop:
            continue
        if words[0] == 'point':
            assert len(words) == 7
            a = b = int(words[4])
        else:
            assert len(words) == 11
            n, m = int(words[4]), end(words[5])
            t = Q(words[6])
            assert 0 < t <= 1 and n >= 24 and (m is None or n <= m)
            hi = Q(1,n)
            lo = Q(0) if m is None else Q(1,m)
            a, b = int(words[7]), end(words[8])
            # Directly solve for all integer denominators in the covered segment.
            upper = (hi*(1+t)+lo*(1-t))/2
            lower = (hi*(1-t)+lo*(1+t))/2
            assert a == ceil(1/upper)
            assert b == (floor(1/lower) if lower else None)
        assert b is None or a <= b
        assert Q(words[-1]) > 0
        margins.append(Q(words[-1]))
        pieces[key].append((a,b))
    assert set(pieces) == set(product(regions,range(start,stop+1)))
    for key, group in pieces.items():
        next_den = 24
        for a,b in sorted(group, key=lambda p:p[0]):
            assert a == next_den, (key,a,next_den)
            next_den = None if b is None else b+1
        assert next_den is None
    print('lines', axis, start, stop, len(pieces), 'pieces',len(margins),
          'minimum',float(min(margins)))


def surface(data, name):
    events = defaultdict(list)
    margins = []
    for words in data:
        if words[:2] != ['pass',name]:
            continue
        a,b,c,d = map(Q,words[2:6])
        assert 0 <= a < b <= Q(1,24) and 0 <= c < d <= Q(1,24)
        assert Q(words[7]) > 0
        margins.append(Q(words[7]))
        events[a].append((1,c,d))
        events[b].append((-1,c,d))
    assert min(events) == 0 and max(events) == Q(1,24)
    active = set()
    for x in sorted(events):
        for sign,c,d in sorted(events[x]):
            if sign == -1:
                active.remove((c,d))
            else:
                assert (c,d) not in active
                active.add((c,d))
        v = Q(0)
        for c,d in sorted(active):
            assert c == v, (name,x,v,c)
            v = d
        assert v == (0 if x == Q(1,24) else Q(1,24))
    assert not active
    print('surface',name,len(margins),'minimum',float(min(margins)))


def read(path):
    with open(path, encoding='utf8') as f:
        return [s.split() for s in f if s.strip()]


def check(paths, names):
    data = [words for path in paths for words in read(path)]
    grid(data,names)
    lines(data,names,'x',3,23)
    lines(data,names,'y',5,24)
    for name in names:
        surface(data,name)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    if sys.argv[1] == 'four':
        data = [words for path in sys.argv[2:] for words in read(path)]
        grid(data,BULK+MARKED,[4])
        lines(data,BULK+MARKED,'y',4,4)
    else:
        check(sys.argv[2:], {'bulk':BULK, 'star':MARKED, 'all':BULK+MARKED}[sys.argv[1]])
