"""Absolute bounds used when a dual identity has a small remainder."""
from fractions import Fraction as Q
from functools import cache
from math import ceil, isqrt, prod

from sampling import partitions


def sqrt_up(n):
    k = isqrt(n)
    return k if k*k == n else k+1


class Bounds:
    def __init__(self, m, cap=None, variance=None):
        if cap is None:
            cap, variance = getattr(m, 'limits', (Q(5, 2), Q(9, 4)))
        assert cap > 0 and variance > 0
        self.model = m
        self.cap, self.v = cap, variance
        r = Q(5, 4)*variance
        self.moment = [1]
        for j in (2, 4, 6, 8):
            def term(h):
                return r**len(h)*cap**(j-2*len(h))
            a = sum(term(h) for h in partitions((1,)*j) if all(len(i) > 1 for i in h))
            b = sum(term(h) for h in partitions((2,)*(j//2)))
            upper = ceil(max(a, b))
            self.moment.extend([sqrt_up(upper*self.moment[-1]), upper])

    @cache
    def bound(self, name):
        kind, *args = name
        if kind in ('e', 'h1', 'z0', 'z1', 't0', 't1', 'p0', 'p1', 'rmean', 'anchor'):
            return 1
        if kind in ('sep', 'z'):
            return self.cap
        if kind == 'top':
            return self.cap**args[0]
        if kind == 'bin':
            t, count, h, p, fields = args
            k = 4*self.cap**h
            if not fields:
                return k*self.moment[sum(p)]
            if len(fields) == 1:
                return 2*k*sqrt_up(self.moment[2*sum(p)])
            assert len(fields) == 2 and not p
            return 4*k
        if kind == 'v':
            return self.v
        if kind == 'power':
            return self.v*self.cap**(args[0]-2)
        if kind == 'raw':
            return self.moment[sum(args[-1])]
        if kind == 'field':
            return 2*sqrt_up(self.moment[2*sum(args[-1])])
        if kind == 'square':
            return 4
        if kind in ('first', 'move'):
            return prod(sqrt_up(self.moment[2*sum(self.model.features[j][1])])
                        for j in args)
        raise KeyError(name)

    def all(self):
        symbols = self.model.symbols
        return [ceil(prod(self.bound(symbols[i]) for i in mon))
                for mon in self.model.system.monoms]


def validate(m, enclosure):
    """Check optional sharper scalar bounds before using any resulting box."""
    if 'V' in m.options and m.region == 'low':
        # Check integer parameters including boundary points.
        if not (23*enclosure(m.x.i) < 1 and 23*enclosure(m.y.i) < 1):
            raise ArithmeticError('large parameter tail hypothesis')
    if hasattr(m, 'exterior') and m.exterior > Q(1, 25):
        x, y = enclosure(m.x.i), enclosure(m.y.i)
        if m.exterior == Q(1,20) and 5*y <= 1:
            pass
        elif m.exterior == Q(1,18) and 6*y <= 1 and 24*x <= 1:
            pass
        elif m.exterior == Q(1,16) and 12*y <= 1 and 64*x <= 1:
            pass
        else:
            raise ArithmeticError('exterior hypothesis')
    if not hasattr(m, 'limits'):
        return
    cap, variance = m.limits

    def covers(q, node):
        if isinstance(node, Q):
            return q >= node
        a = enclosure(node.i)
        return a*q.denominator <= q.numerator

    if cap < Q(5, 2):
        if not (covers(cap, m.Csharp) and covers(cap, m.Jmax)):
            raise ArithmeticError('point coefficient bound')
    if variance < Q(9, 4):
        if not (4 * enclosure(m.x.i) <= 1 and (covers(variance, m.vr[1]) or covers(variance, m.vmax))):
            raise ArithmeticError('variance bound')


def strengthen(m, mode='mixed'):
    """Supply elementary boxes for high products before solving."""
    from algebra import Poly, System
    assert 'system' not in m.__dict__
    terms = System(m).monoms
    bounds = Bounds(m)
    for mon in terms[1:]:
        sym = [m.symbols[i] for i in mon]
        if mode == 'mixed' and len(sym) < 2 and not any(i[0] == 'power' for i in sym):
            continue
        if mode == 'core':
            tags = {i[0] for i in sym}
            if tags-{'e', 'v', 'power', 'field'} or ('field' in tags and len(sym) < 3):
                continue
        h = ceil(prod(bounds.bound(name) for name in sym))
        z = Poly({mon: 1})
        m.ge('absolute', h-z)
        m.ge('absolute', h+z)
