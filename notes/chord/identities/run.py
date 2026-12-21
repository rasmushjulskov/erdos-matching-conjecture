"""Reconstruct every matrix for algebraically independent parameters."""

from fractions import Fraction as Q
import sys

from boundary import Boundary
from compare import read, compare
from formal import m, r, b, B, bt, Bt, atom
from order import Order
from prices import Prices
from spectral import Spectral
from tests import Book
from regular import report


class Identities(Boundary, Order, Prices, Spectral, Book):
    def derive(self):
        self.spectral()
        self.boundary()
        self.scalars()
        self.states()
        if self.interval:
            self.sites()
            self.traces()
            self.costs()
            self.selector()
            self.links()
            self.order()
            self.products()
        return self


def tamper(book, wire):
    def rejected():
        try:
            compare(book, wire)
        except (AssertionError, ArithmeticError):
            return
        raise ArithmeticError("corruption accepted")

    rows, bounds, _, _ = wire
    a = (m - 3) * (m - 4) * (r - 3) * (r - 4)
    for i, tag in enumerate(
        [
            "insertion",
            "trace 1w",
            "joint lower",
            "anchor upper",
            "selector",
            "link sharp",
            "boundary True",
            "marked means",
        ]
    ):
        data = rows[tag][0][1]
        entry = data[-1]
        data[-1] += a * (m, r, b, B, bt, Bt, 1, 1)[i] * atom("e") * Q(1, 2**300)
        rejected()
        data[-1] = entry
    old = bounds[0]
    bounds[0] += a
    rejected()
    bounds[0] = old
    save = rows.pop("ordered mark")
    rejected()
    rows["ordered mark"] = save
    compare(book, wire)
    print("PASS ten corruptions rejected, including changes invisible at k=4,5 or r=3,4")


def run(names):
    counters = [0] * 3
    assert len(set(names)) == len(names) > 0
    for name in names:
        for area in ["four", "grid", "x", "y", "corner"]:
            book = Identities(name, area).derive()
            wire = read(name, area)
            tallies = compare(book, wire)
            print(name, area, *tallies, flush=True)
            for i, n in enumerate(tallies):
                counters[i] += n
            if (name, area) == ("medium", "grid"):
                tamper(book, wire)
    print(
        "PASS",
        len(names) * 5,
        "systems,",
        counters[0],
        "moment rows,",
        counters[1] - counters[0],
        "absolute rows,",
        counters[2],
        "coefficient positions",
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    run(sys.argv[1:] or ["low", "high", "middle", "far", "small", "medium", "large"])
    report()
