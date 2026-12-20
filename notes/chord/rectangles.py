"""Dyadic coverage of the unbounded corner. All leaves have strict signs."""
from fractions import Fraction as Q
import sys
import time

from flint import ctx

from corner import Rectangle
from fixed import make
from grid import BULK, limits
from surface import trial


def policy(name):
    # Starting subdivisions, polynomial degree, enclosure order, base diagonal.
    return dict(high=(4, 4, 2, 6, 2.e-5),
                low=(8, 4, 4, 7, 3.e-7),
                middle=(8, 4, 4, 7, 2.e-7),
                far=(8, 4, 4, 7, 1.e-7))[name]


def cover(eng, name, layout, cut=24, detail=False):
    """Split each failed rectangle into halves and only count verified leaves."""
    nx, ny, degree, order, amp = layout
    assert min(nx, ny) >= 1 and cut >= 24
    count, fresh, tries = 0, 0, 0
    worst = float('inf')
    area = Q(0)
    started = time.perf_counter()

    def visit(box, seed, depth):
        nonlocal count, fresh, tries, worst, area
        if depth > 25:
            raise ArithmeticError(('depth', name, box))
        w, h = box.x1-box.x0, box.y1-box.y0
        text = f'{box.x0} {box.x1} {box.y0} {box.y1}'
        tries += 1
        try:
            costs, new, kind = trial(eng, box, degree, order, seed, amp=amp)
            fresh += kind == 'new'
            if costs[0].is_finite() and costs[0] < 0:
                gap = float((-costs[0]).lower())
                worst = min(worst, gap)
                count += 1
                area += w*h
                print('pass', name, text, kind, '%.9g' % gap, count, tries,
                      '%.4f' % float(area*cut**2), '%.1f' % (time.perf_counter()-started))
                return new
            axis = 'x' if costs[1].upper() < costs[2].upper() else 'y'
            if detail:
                print('split', name, text, axis, kind,
                      *('%.3g' % float(z.upper()) for z in costs))
            seed = new
        except ArithmeticError as error:
            print('split', name, text, error)
            axis = 'x' if w >= h else 'y'
            seed = None
        if w > 16*h or h > 16*w:
            axis = 'x' if w > h else 'y'
        # Avoid repeatedly following a singular seed near a vanishing column.
        if depth % 5 == 4:
            seed = None
        first, second = box.split(axis)
        left = visit(first, seed, depth+1)
        return visit(second, seed if seed is not None else left, depth+1)

    for i in range(nx):
        warm = None
        for j in range(ny):
            rect = Rectangle(Q(i, cut*nx), Q(i+1, cut*nx), Q(j, cut*ny), Q(j+1, cut*ny))
            warm = visit(rect, warm, 0)
    assert area == Q(1, cut**2) and worst > 0
    print('surface', name, cut, count, tries, fresh, '%.9g' % worst,
          round(time.perf_counter()-started, 2))


if __name__ == '__main__':
    ctx.prec = 128
    regions = sys.argv[1].split(',') if sys.argv[1] != 'bulk' else BULK
    for name in regions:
        eng = make(name, 'core', 'V' if name == 'low' else '', limits=limits(name, True))
        cover(eng, name, policy(name), detail=True)
