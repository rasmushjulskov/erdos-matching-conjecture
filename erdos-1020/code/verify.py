"""Replay a directory of polynomial squares with integer arithmetic only."""

import argparse
import json
import zlib
from fractions import Fraction as Q
from pathlib import Path

import scalars
import squares
from box import Cell
from exact import check


def region(spec):
    case, a, b, c, d, p, q, n, m, degree = spec
    assert case in ("A", "4", "F") and all(type(i) is int for i in spec[1:])
    assert a >= 2 and c >= 3 and (not b or b >= a) and (not d or d >= c)
    assert a != 2 or b == 2
    assert n >= 1 and m >= 1 and degree >= 0 and min(p, q) >= 0
    if not q:
        # sigma = p/r
        assert p * p <= c
    elif p:
        # sigma = p/q
        assert d and p * p * d <= q * q
    return Cell((a, b), (c, d))


def matrix(spec):
    cell = region(spec)
    p, q = spec[5:7]
    sigma = Q(p, q) if q else p
    g = scalars.gap(cell.m, cell.r)
    return squares.system(spec[0], cell.m[0] == 2, g, sigma)


def verify(spec, cost):
    cell = region(spec)
    n, m, degree = spec[7:]
    margin = check(matrix(spec), cell, n, m, cost, degree)
    assert margin < 0, (spec, margin)
    return -margin


def tile(specs):
    """Check all integers by sweeping the events in both coordinates."""
    for spec in specs:
        region(spec)
    for case in ("A", "4", "F"):
        rects = [s[1:5] for s in specs if s[0] == case]
        changes = (
            {2} | {a for a, _, _, _ in rects} | {b + 1 for _, b, _, _ in rects if b}
        )
        for i in sorted(changes):
            right = 2
            for c, d in sorted(
                (c, d) for a, b, c, d in rects if a <= i and (not b or i <= b)
            ):
                assert right and right + 1 == c, (case, i, right, c)
                right = d
            assert right == 0, (case, i, right)


def load(path):
    spec, cost = json.loads(zlib.decompress(path.read_bytes()))
    return tuple(spec), cost


def run(folder):
    assert scalars.run()
    paths = sorted(Path(folder).glob("*.cert"))
    specs = []
    margins = []
    for path in paths:
        spec, cost = load(path)
        v = verify(spec, cost)
        print(path.name, "margin %.6g" % v, flush=True)
        specs.append(spec)
        margins.append(v)
    tile(specs)
    print(
        "Covered all three cases with %d rectangles, minimum margin %.6g"
        % (len(paths), min(margins))
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    run(parser.parse_args().folder)
