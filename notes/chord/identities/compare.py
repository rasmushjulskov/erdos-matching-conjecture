"""Read the actual coefficient indices and compare in a rational function field."""

from collections import defaultdict, namedtuple
from fractions import Fraction as Q
from pathlib import Path
import sys

from formal import R, P, ONE, b, B, r, m, bt, Bt
from population import rho
from tests import FEATURES
from sizes import limits as column_bounds

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "exact"))
from check import system


def parameters():
    return dict(x=1 / m, y=1 / r, b=b, B=B, bt=bt, Bt=Bt, change=(B - b) / rho)


def interpret(ops):
    """The first of the two systems to compare. Parse just the wire format."""
    pars = parameters()
    pool = []
    for kind, i, j in ops:
        if kind == "const":
            z = R(i)
        elif kind == "input":
            z = pars[i]
        elif kind == "inv":
            z = ONE / pool[i]
        else:
            assert 0 <= i < len(pool) and 0 <= j < len(pool)
            z = {"+": R.__add__, "-": R.__sub__, "*": R.__mul__}[kind](pool[i], pool[j])
        pool.append(z)
    return pool


Ordered = namedtuple("Ordered", "blocks entries cols caps layout endpoints")


def read(name, area, *, ordered=False):
    equation, caps, C, V = system(name, area)
    assert equation.model.features == FEATURES
    f = interpret(equation.graph.ops)
    names = equation.model.symbols
    assert len(set(names)) == len(names)
    cols = [tuple(sorted(names[i] for i in mon)) for mon in equation.monoms]
    assert len(set(cols)) == len(cols) == equation.ncols
    assert cols[0] == ()
    assert all(not name[0].startswith("@") for name in names)
    data = [dict() for _ in range(equation.nrows)]
    for i, j, z in equation.indices:
        assert 0 <= i < len(data) and 0 <= j < len(cols) and 0 <= z < len(f)
        assert cols[j] not in data[i]
        data[i][cols[j]] = f[z]
    blocks = defaultdict(list)
    offset = 0
    limits = column_bounds(cols, C, V, area)
    assert limits == dict(zip(cols, caps, strict=True))
    for tag, i, n in equation.blocks:
        assert offset == i and n >= 0
        count = max(1, n * (n + 1) // 2)
        entries = [P(row) for row in data[i : i + count]]
        assert len(entries) == count
        if tag == "absolute":
            assert n == 1 and len(entries[0].data) == 2
            (q,) = set(entries[0].data) - {()}
            assert entries[0].data[()] == limits[q] and entries[0].data[q] in (1, -1)
        else:
            blocks[tag].append((n, entries))
        offset += count
    assert offset == equation.nrows
    model = equation.model

    def val(c):
        return R(c) if isinstance(c, (int, Q)) else f[c.i]

    bounds = [val(t) for t in (*model.er, *model.vr, model.Csharp, model.Jmax, model.vmax)]
    if ordered:
        return Ordered(blocks, [P(row) for row in data], cols, caps, equation.blocks, bounds)
    return blocks, bounds, equation.nrows, len(equation.indices)


def compare(book, compiled):
    rows, bounds, nrows, ncoeffs = compiled
    for i, (expr, entry) in enumerate(
        zip([*book.er, *book.vr, book.Cu, book.Ju, book.Vmax], bounds, strict=True)
    ):
        if expr != entry:
            raise AssertionError(("endpoint", i, expr - entry))
    assert set(book.items) == set(rows), (
        set(book.items) - set(rows),
        set(rows) - set(book.items),
    )
    tested = 0
    for key, items in book.items.items():
        assert len(rows[key]) == len(items), (key, len(rows[key]), len(items))
        # One-dimensional Gram matrices are stored before larger blocks.
        items = sorted(items, key=lambda block: block[0] > 1)
        for pos, ((d, entries), (n, expected)) in enumerate(zip(rows[key], items, strict=True)):
            assert d == n, (key, d, n)
            for i, (actual, wanted) in enumerate(zip(entries, expected, strict=True)):
                if actual != wanted:
                    diff = actual - wanted
                    first = next(iter(diff.data))
                    raise ArithmeticError(
                        (
                            book.region,
                            book.area,
                            key,
                            pos,
                            i,
                            len(diff.data),
                            first,
                            str(diff.data[first])[:240],
                        )
                    )
                tested += 1
    return tested, nrows, ncoeffs
