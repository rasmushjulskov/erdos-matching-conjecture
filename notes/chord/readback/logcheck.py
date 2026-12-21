"""Check full sign transcripts against both pinned sets of domain headers.

This is an inventory and reporting check. Only the arithmetic runner
tests signs. It obtains its domains from the proved covering lists.
"""
from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
import re
from payload import data, key
from attest import unseal


def inventory():
    groups = defaultdict(set)
    for _, _, _, head in data(None, None):
        _, kind, name, *args = head.split()
        if name == "high":
            continue
        if kind == "rect":
            area = "corner"
        elif kind == "point":
            k, r = map(int, args)
            area = "four" if k <= 4 else "x" if k > 24 else "y" if r > 23 else "grid"
        else:
            axis, j = args[:2]
            area = "four" if axis == "y" and int(j) <= 4 else axis
        z, index, _ = key(head)
        assert z == name
        dst = groups[area + "-" + z]
        assert index not in dst, (head, index)
        dst.add(index)
    assert len(groups) == 30 and sum(map(len, groups.values())) == 6061
    return dict(groups)


def verify_list(log, expected):
    got = defaultdict(set)
    for line in log.splitlines():
        group, path = line.split()
        region, name = path.split("/")
        assert region == group.split("-")[1] and name not in got[group]
        got[group].add(name)
    assert got == expected
    return sum(map(len, got.values()))


def verify(log, expected):
    seen = {}
    lines = unseal(log).strip().splitlines()
    assert len(lines) == 2 * len(expected) + 1
    for i in range(len(expected)):
        begin, group, length = lines[2 * i].split()
        assert begin == "BEGIN" and group in expected and group not in seen
        assert int(length) == len(expected[group])
        tag, title, size, what, ratio, kind, low, index, elapsed = lines[2 * i + 1].split()
        assert tag == "PASS" and title == group and size == length
        assert (what, kind) == ("minimum", "lower") and index in expected[group]
        assert re.fullmatch(r"[0-9]+ms", elapsed)
        num, den = map(int, ratio.split("/"))
        assert den == (16 if group == "corner-low" else 1000) * (1 << 304)
        assert num > 0 and low == str(10**15 * num // den) + "e-15"
        seen[group] = Fraction(num, den), index
    assert seen.keys() == expected.keys()
    count = sum(map(len, expected.values()))
    assert lines[-1] == f"PASS {len(seen)} groups {count} strict signs"
    return min((q, g, idx) for g, (q, idx) in seen.items())


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    cli = ArgumentParser()
    cli.add_argument("transcript", type=Path)
    modes = cli.add_mutually_exclusive_group()
    modes.add_argument("--list", action="store_true")
    modes.add_argument("--direct", action="store_true")
    args = cli.parse_args()
    text = args.transcript.read_text()
    groups = inventory()
    if args.direct:
        count = sum(map(len, groups.values()))
        assert unseal(text).splitlines() == [f"BEGIN verify {count} keys", "PASS verify w = true"]
        print("PASS direct acceptance record for", count, "witness entries")
    elif args.list:
        print("PASS", verify_list(text, groups), "domains agree across both inventories")
    else:
        q, g, name = verify(text, groups)
        print("PASS", len(groups), "groups, minimum", g, name, int(q * 10**15), "x 10^-15")
