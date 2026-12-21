#!/usr/bin/env python3
"""The two supplementary readers must restrict sharper variance caps to k >= 5."""
from fractions import Fraction as Q
from pathlib import Path
import sys
from types import SimpleNamespace

CHORD = Path(__file__).resolve().parents[1] / "notes/chord"
sys.path.insert(0, str(CHORD / "exact"))
from compact import location
import bounds
import limits
from payload import data


def exercise(x, sharp):
    # All other bounds hold, so the x-limit is the only possible rejection.
    variance = Q(1) if sharp else Q(9, 4)
    model = SimpleNamespace(options="", region="low", limits=(Q(5, 2), variance),
                            Csharp=Q(1), Jmax=Q(1), vr=(Q(0), Q(1)), vmax=Q(1),
                            x=SimpleNamespace(i=0))
    readers = (
        lambda: bounds.validate(model, lambda _: x),
        lambda: limits.validate(model, [SimpleNamespace(upper=lambda: x)], *model.limits),
    )
    for reader in readers:
        try:
            reader()
            passed = True
        except ArithmeticError as err:
            if "variance" not in str(err):
                raise
            passed = False
        if passed != (not sharp or x <= Q(1, 4)):
            raise ValueError(f"Incorrect variance check at x={x}, sharp={sharp}")


def main():
    for x in (Q(1, 2), Q(1, 3), Q(1, 4), Q(1, 5), Q(1, 24), Q(1, 4) + Q(1, 2**100)):
        for sharp in (False, True):
            exercise(x, sharp)
    count = 0
    for _, _, _, header in data(None, None):
        _, kind, _, *args = header.split()
        if kind == "point":
            x = Q(1, int(args[0])-1)
        elif kind == "rect":
            x = Q(args[1])
        elif args[0] == "y":
            x = Q(1, int(args[1])-1)
        else:
            x = Q(args[2]) + Q(args[3])*Q(args[4])
        if (location(header)[1] == "four") != (x > Q(1, 4)):
            raise ValueError(f"wrong area for {header}")
        count += 1
    if count != 6383 + 488:
        raise ValueError("incomplete archive")
    print(f"PASS 24 variance controls and the matching-size ranges of {count} original entries")


if __name__ == "__main__":
    main()
