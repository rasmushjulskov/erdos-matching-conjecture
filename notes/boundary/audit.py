"""Literal audit of the boundary measure and both moment contractions."""

from math import comb
from pathlib import Path
from itertools import combinations
import sys
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from emc_exact import preset, b1, constants


def audit(k, r, g, h, star=False):
    n = k * r - 1
    t = r - 1
    W = range(n)
    upper = list(combinations(W, r))
    # Integer scaling of T, A and U. This leaves all identities homogeneous.
    d = constants(k - 1, r)[2]
    A, B = d.denominator * r, d.numerator
    T = {
        x: A * int(x in g) + B * sum(y in h for y in combinations(x, t)) for x in upper
    }
    raw = [sum(T[x] for x in upper if i in x) for i in W]
    c = [n * e - sum(raw) for e in raw]
    assert sum(c) == 0 and c == sorted(c, reverse=True)
    full = [sum(e**j for e in c) for j in range(4)]

    def powers(x):
        return [sum(c[i] ** j for i in x) for j in range(4)]

    C = {x: powers(x) for x in upper}

    def phi(y, m, p):
        v = y[1]
        return sum(
            comb(p, q) * v ** (p - q) * (v * m[q] - t * m[q + 1]) for q in range(p + 1)
        )

    u = [0] * 3
    v = [0] * 3
    for x in upper:
        L = C[x][1]
        J = [j for j in x if tuple(i for i in x if i != j) in h]
        P = sum(L - r * c[j] for j in J)
        assert P >= 0
        assert not P or x in g
        if not P:
            continue
        D = sum(A - T[z] for z in combinations(set(W) - set(x), r))
        assert D >= 0 and (not star or D == 0)
        for p in range(3):
            u[p] += P * L**p
            v[p] += P * D * L**p
    a = [0] * 3
    b = [0] * 3
    for y in h:
        f = powers(y)
        s = [p - q for p, q in zip(full, f)]
        for p in range(3):
            a[p] += phi(f, s, p)
        for z in combinations(set(W) - set(y), r):
            R = [p - q for p, q in zip(s, C[z])]
            for p in range(3):
                b[p] += phi(f, R, p) * (A - T[z])
    assert u == a and v == b
    for w in [u, v]:
        assert w[0] * w[2] >= w[1] ** 2
    return int(bool(u[0])), int(bool(v[0])), int(v[0] * v[2] > v[1] ** 2)


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    layers = [list(combinations(range(8), a)) for a in (3, 2)]
    with tempfile.TemporaryDirectory() as td:
        path = Path(td) / "dump"
        subprocess.run(
            [
                ROOT / "tools/bin/ls_search",
                "--k",
                "3",
                "--r",
                "3",
                "--mode",
                "exhaust",
                "--dump",
                path,
            ],
            stdout=subprocess.DEVNULL,
            check=True,
        )
        counts = [0, 0, 0]
        lines = path.read_text().splitlines()
        assert len(lines) == 2431
        for line in lines:
            g, h = [
                {x for x, b in zip(layer, bits) if b == "1"}
                for layer, bits in zip(layers, line.split())
            ]
            counts = [a + b for a, b in zip(counts, audit(3, 3, g, h))]
        print(
            len(lines),
            "ideals at (3,3). Positive boundary mass, residual mass, residual determinant",
            counts,
        )
    for k, r in [(3, 4), (4, 3), (5, 3), (6, 3)]:
        counts = [0, 0, 0]
        for name in [
            "star",
            "hm",
            "chm",
            "clique",
            *[f"frankl:{j}" for j in range(2, r)],
        ]:
            g = preset(k, r, name)
            h = b1(k, r, g)
            counts = [a + b for a, b in zip(counts, audit(k, r, g, h, name == "star"))]
        print(k, r, "presets", counts)


if __name__ == "__main__":
    main()
