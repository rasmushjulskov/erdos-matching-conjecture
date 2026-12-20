"""Last part of the near-star proof. Rational boxes and integer Gram signs."""
from fractions import Fraction as Q
import sys
import time

from flint import ctx

from corner import Rectangle
from integer import cost
from marked import BINS
from stars import engine
from star_lines import center
from surface import matrices, deform, check_bounds
import witness


def trial(eng, rect, degree, order, warm):
    """Choose a dual at the centre, then test a polynomial deformation."""
    s = eng.system
    coeffs, error = rect.expand(s.graph, order)
    check_bounds(s, coeffs, error)
    data = matrices(s, coeffs, degree)
    y, score, kind = center(eng, data[0, 0], warm, 'xy')
    # A poor extrapolated seed can cost more subdivisions than a fresh search.
    if kind == 'warm' and score < 6e-7:
        y, score, kind = center(eng, data[0, 0], None, 'xy')
    exp, eta = (.60, 1.e-8)
    if rect.x1 < Q(1, 2000) or rect.y1 < Q(1, 2000):
        exp, eta = .55, 5.e-8
    f = deform(eng, data, y, exp, eta)
    ans = cost(s, coeffs, error, f, degree, order, 2)
    if ans[0] < 0:
        witness.rectangle(s,rect,degree,order,f)
    return ans, y, kind, score


def cover(eng, name, layout, cut=24, detail=True):
    nx, ny, degree, order = layout
    assert min(nx, ny) >= 1 and cut == 24
    count, fresh, tries = 0, 0, 0
    worst = None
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
            values, new, kind, margin = trial(eng, box, degree, order, seed)
            fresh += kind == 'new'
            if values[0] < 0:
                gap = -values[0]
                worst = gap if worst is None else min(worst, gap)
                count += 1
                area += w*h
                print('pass', name, text, kind, '%.9g' % float(gap), count, tries,
                      '%.4f' % float(area*cut**2), '%.1f' % (time.perf_counter()-started))
                return new
            axis = 'x' if values[1] < values[2] else 'y'
            if detail:
                print('split', name, text, axis, kind, '%.3g' % margin,
                      *('%.3g' % float(z) for z in values))
            seed = new
        except ArithmeticError as error:
            print('split', name, text, error)
            axis = 'x' if w >= h else 'y'
            seed = None
        if w > 16*h or h > 16*w:
            axis = 'x' if w > h else 'y'
        if depth % 5 == 4:
            seed = None
        left, right = box.split(axis)
        first = visit(left, seed, depth+1)
        return visit(right, seed if seed is not None else first, depth+1)

    for i in range(nx):
        warm = None
        for j in range(ny):
            rect = Rectangle(Q(i, cut*nx), Q(i+1, cut*nx), Q(j, cut*ny), Q(j+1, cut*ny))
            warm = visit(rect, warm, 0)
    assert area == Q(1, cut**2) and worst > 0
    print('surface', name, cut, count, tries, fresh, '%.9g' % float(worst),
          round(time.perf_counter()-started, 2))


if __name__ == '__main__':
    ctx.prec = 128
    params = {'small': (8, 4, 4, 7), 'medium': (12, 6, 4, 7), 'large': (8, 4, 4, 7)}
    for name in (sys.argv[1].split(',') if sys.argv[1] != 'all' else BINS):
        eng = engine(name, narrow=True, exterior=Q(1, 20))
        layout = tuple(map(int, sys.argv[2:])) if len(sys.argv)>2 else params[name]
        cover(eng, name, layout)
