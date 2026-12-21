"""Integer packing and covering checks on both archived sets of pieces.

In each region we exhibit a set of integer pairs such that each original
piece contains at most one pair. This lower bound matches the number left
by the endpoint rule. It concerns subcollections of the given pieces,
without any new mathematical exclusions or enlarged domains.
"""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from payload import data, key


REGIONS = ("low", "middle", "far", "small", "medium", "large")


def reciprocal(a, b):
    """Integer interval cut out by 0 <= a <= 1/n <= b, with None for infinity."""
    assert 0 <= a <= b <= Q(1, 24) and b > 0
    return (b.denominator + b.numerator - 1) // b.numerator, (
        a.denominator // a.numerator if a else None
    )


def hit(span, n):
    lo, hi = span
    return lo <= n and (hi is None or n <= hi)


def levels(intervals):
    # The hit pattern is constant up to the next start or first point past an end.
    cuts = {24}
    for lo, hi in intervals:
        cuts.add(lo)
        if hi is not None:
            cuts.add(hi + 1)
    return sorted(cuts)


def headers():
    lattice = defaultdict(dict)
    for _, _, _, h in data(None, None):
        if h.split()[2] == "high":
            continue
        z, name, _ = key(h)
        t, *numbers = name.split("-")
        v = list(map(int, numbers))
        keep = True
        if t == "p":
            m, r = v
            x, y = (m, m), (r, r)
        elif t in ("x", "y"):
            j, a, b, c, d = v
            u = reciprocal(Q(a, b), Q(c, d))
            x, y = (u, (j, j)) if t == "x" else ((j, j), u)
        else:
            assert t == "c"
            a, b, c, d = (Q(v[i], v[i + 1]) for i in range(0, 8, 2))
            x, y = reciprocal(a, b), reciprocal(c, d)
            # Assign the common endpoint to the child with larger reciprocal.
            keep = d == Q(1, 24) or c * (d.denominator // d.numerator + 1) <= 1
        assert name not in lattice[z]
        lattice[z][name] = x, y, keep
    return lattice


def direct(z, m, r):
    # The overlap at far, m=2, r=3 counts once.
    return (
        (m, r) == (2, 3)
        or (z == "far" and r == 3 and 2 <= m <= 6)
        or (z == "low" and (m, r) == (4, 3))
    )


def check(z, pieces):
    core, arms, boxes = {}, defaultdict(dict), {}
    selected = set()
    for name, (x, y, keep) in pieces.items():
        m, r = x[0], y[0]
        if keep:
            selected.add(name)
        if m < 24 and r < 24:
            assert x == (m, m) and y == (r, r) and (m, r) not in core
            core[m, r] = name
        elif m < 24:
            assert x == (m, m)
            arms["y", m][name] = y
        elif r < 24:
            assert y == (r, r)
            arms["x", r][name] = x
        else:
            assert name[0] == "c"
            boxes[name] = x, y
    assert set(core) == set(product(range(2, 24), range(3, 24)))
    assert set(arms) == (
        {("x", r) for r in range(3, 24)} | {("y", m) for m in range(2, 24)}
    )
    incidence = {point: {name} for point, name in core.items()}
    for (axis, j), intervals in arms.items():
        for i in levels(intervals.values()):
            point = (i, j) if axis == "x" else (j, i)
            assert point not in incidence
            incidence[point] = {n for n, u in intervals.items() if hit(u, i)}
    xs = levels(x for x, _ in boxes.values())
    ys = levels(y for _, y in boxes.values())
    for i, j in product(xs, ys):
        incidence[i, j] = {n for n, (x, y) in boxes.items() if hit(x, i) and hit(y, j)}
    assert all(selected & hits for hits in incidence.values())

    # Matching lower bound. Pairwise disjoint sets of possible covering pieces
    # force at least one choice per witness, even allowing the omitted boxes.
    used, witnesses = set(), []
    for point, hits in sorted(incidence.items(), key=lambda p: (len(p[1]), p[0])):
        if not (used & hits):
            witnesses.append(point)
            used.update(hits)
    assert len(witnesses) == len(selected)
    counts = Counter(name for point in witnesses for name in incidence[point])
    assert max(counts.values()) == 1
    assert all(counts[name] == 1 for name in selected)
    remaining = [p for p in witnesses if not direct(z, *p)]
    saved = set(pieces) - selected
    print(
        z,
        len(pieces),
        "pieces,",
        len(selected),
        "necessary,",
        len(remaining),
        "after direct proofs",
    )
    for name in sorted(saved):
        x, y = boxes[name]
        assert x[1] is None or x[0] <= x[1]
        assert y[1] is not None and y[1] <= y[0]
        print("  omit", name, "empty" if y[1] < y[0] else f"shared rank {y[0]}")
    return witnesses, len(remaining)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    pieces = headers()
    assert set(pieces) == set(REGIONS)
    digest, lengths, total = sha256(), [], 0
    for z in REGIONS:
        witnesses, n = check(z, pieces[z])
        for i, j in sorted(witnesses):
            digest.update(f"{z} {i} {j}\n".encode())
        lengths.append(n)
        total += len(witnesses)
    assert lengths == [1229, 993, 975, 748, 1196, 900]
    assert (
        sum(map(len, pieces.values())) == 6061
        and total == 6052
        and sum(lengths) == 6041
    )
    print("PASS 6052 distinct required choices, 6041 after direct proofs")
    print("witnesses SHA-256", digest.hexdigest())


if __name__ == "__main__":
    main()
