"""Exact hint search for SectionTests. No output has proof authority."""

from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from argparse import ArgumentParser
from pathlib import Path

U = 1 << 96
S = 1000000


@dataclass(frozen=True, slots=True)
class Ball:
    left: int
    r: int = 0
    e: int = 0

    def __neg__(a):
        return Ball(a.r, a.left, a.e)

    def __add__(a, b):
        b = as_ball(b)
        return Ball(a.left + b.left, a.r + b.r, a.e + b.e)

    __radd__ = __add__

    def __sub__(a, b):
        return a + (-b)

    def __rsub__(a, b):
        return b + (-a)

    def __mul__(a, b):
        b = as_ball(b)
        v = a.left * b.left + a.r * b.r
        w = a.left * b.r + a.r * b.left
        e = a.e * (abs(b.left - b.r) + b.e) + abs(a.left - a.r) * b.e
        return Ball(v // U, w // U, e // U + 2)

    __rmul__ = __mul__

    def __pow__(a, b):
        if b == 2:
            return a * a
        if b == 4:
            return (a * a) ** 2
        raise ValueError(b)

    def __truediv__(a, b):
        b = as_ball(b)
        d = b.left - b.r
        if d <= b.e:
            raise ZeroDivisionError(b)
        left = U * a.left // d
        r = U * a.r // d
        return Ball(left, r, (U * a.e + abs(left - r) * b.e + d) // (d - b.e) + 1)

    def __rtruediv__(a, b):
        return as_ball(b) / a

    def positive(a):
        return a.e + a.r < a.left

    def upper(a):
        return (a.left - a.r + a.e) * S // U + 1

    def lower(a):
        return Fraction(a.left - a.r - a.e, U)


@lru_cache(None)
def one(n):
    assert isinstance(n, int) and n >= 0
    return Ball(U * n)


def as_ball(a):
    if isinstance(a, Ball):
        return a
    return one(a) if a >= 0 else -one(-a)


def rn(a, b):
    return one(a) / one(b)


def band(lo, hi):
    u = rn(1, lo)
    left = rn(1, hi) if hi else one(0)
    return (u + left) / 2 + (u - left) / 2 * Ball(0, 0, U)


def inputs(m, y):
    def weight(k):
        d = one(1)
        for j in range(1, k):
            d = d * (1 - 1 / (k - j * y))
        return d / (1 - d * y / (1 - y))

    b, B = weight(m + 1), weight(m)
    return rn(1, m), y, b, B, (B - b) * (m - y)


# Upper ranks, covariance weights, strict margins and mixed-term slopes.
ROWS = {
    4: (6, 10, 74000, 490),
    5: (8, 25, 90000, 570),
    6: (15, 70, 103500, 680),
    7: (48, 100, 118000, 750),
    8: (0, 100, 137000, 780),
    9: (0, 100, 150000, 770),
    **{
        m: (0, 90, 165000, t)
        for m, t in zip(range(10, 16), [770, 780, 780, 780, 790, 790])
    },
}


def signs(params, hint, coarse=False):
    x, y, b, B, change = params
    W, G, T = hint
    w, gamma, t = rn(W, 100), rn(G, S), rn(T, 1000)
    h, A, R = 1 - b, 1 - B, 1 - y
    d = 1 - x * y
    rho = x / d
    c = x * R / (1 - 2 * x * y)
    F = 1 + x * R
    theta = (1 - B * R) / (1 - x * R)
    xi = x * theta
    beta = B * R + (F - x / B) - 2 * (x * R) * theta
    keep = 1 - rho * A / B
    drop = rho * R
    tau = x / (1 - 2 * x * y)
    phi = (1 - x) / (2 * rn(7, 10))
    zeta = change / b
    start = b * y / (1 - y + b * y) + rn(3, 10)
    Z = A * (1 + rho)
    g = 1 - rn(4, 5) - Z
    lm = rn(7, 10)
    cut = rn(12, 25)
    C = 2 * A - 1
    half_low = c * (1 - x) / 2
    half_high = c * (1 + x) / 2
    K = h * (1 - start) + C * start
    cap = A**4 * K / (4 * b**4 * (C + K))
    charge = theta * A**2 / (b * (1 - c) * (1 - xi))

    def pi(e):
        return y * F * h * (1 - h * (1 - e))

    def q(e):
        return (B + A * e / (1 + rho)) / b

    def base(e):
        return b * q(e) - (1 + B * e) * zeta + x * gamma

    def top(e):
        return (
            (b * h + (B - b) ** 2 * e - B**2 * pi(e)) / b
            - (A + (B - b) * (1 - e)) * zeta
            - base(e)
        ) / (b * (1 - x**2))

    def polar(e, i, j):
        p, p2 = h * i, h * j
        u = 1 - e
        hi, hj = F * h - x * R * p, F * h - x * R * p2
        z = Z - A + u * ((1 - Z) * hj - b * Z) + keep * x * (A - u * hj)
        V = (
            b * Z**2
            + (hj - p2) * g**2
            + p2 * (g + phi) ** 2
            - u * (g * hi + phi * p - b * Z) * (g * hj + phi * p2 - b * Z)
        )
        cf = (2 * lm * p * z - drop * x * p * (1 - u * p2) - lm**2 * tau * V) / (
            2 * lm * (rn(4, 5) - x * keep)
        )
        raw = (
            A * h
            - theta * h**2 * u
            + (A * (1 - x / B) * p - beta * (p * u * hj - w * cf)) / F
        )
        return (
            d / b * raw
            + xi * zeta * (h * u - A * e)
            - xi * (A**2 / b) * (c * (e - pi(e)) / (1 - c))
            - (1 - xi) * base(e)
        )

    def line(e):
        return (
            B
            / (1 + half_low)
            * (
                half_high * (t * (e - pi(e)) + top(e) / t) / 2
                + half_low * ((zeta + (B - b) / b) * e - B / b * pi(e))
            )
        )

    def dprice(e):
        return x**2 * top(e) + (1 - e) * zeta**2

    def zfactor(e):
        return 4 * charge * q(e) ** 2 * (1 - e)

    need = (A / F) ** 2 * cap
    ends = [start, cut]
    D = max([1] + [(dprice(e) / (4 * q(e) * x)).upper() for e in ends])
    P = max([1] + [(need / zfactor(e)).upper() for e in ends])
    if coarse:
        # Even the lower bounds for the two prices are too expensive.
        D = int(max((dprice(e) / (4 * q(e) * x)).lower() * S for e in ends))
        P = int((need / (4 * charge * q(start) ** 2 * (1 - cut))).lower() * S)
    dist, prod = rn(D, S), rn(P, S)
    tests = [t, dist, prod, theta, 1 - 2 * xi, C, h - C, start, cut - start]
    for e in (start, one(1)):
        left, r = polar(e, one(0), one(0)), polar(e, one(1), one(1))
        m = polar(e, one(0), one(1)) + polar(e, one(1), one(0))
        tests.extend([left, r, max(m, 4 * left * r - m**2, key=Ball.lower)])
    tests.extend([-top(cut), -top(one(1))])
    for e in ends:
        tests.extend(
            [
                x * (gamma - dist - prod) - line(e),
                4 * q(e) * x * dist - dprice(e),
                4 * charge * prod * q(e) ** 2 * (1 - e) - need,
            ]
        )
    return (W, G, T, D, P), tests


def check(m, lo, hi, extra=None):
    try:
        vals, tests = signs(inputs(m, band(lo, hi)), extra or ROWS[m][1:])
    except ZeroDivisionError:
        return None
    if all(t.positive() for t in tests):
        return vals
    return None


def pick(m, R=None):
    hi = ROWS[m][0] if R is None else R
    lo = 3
    while not hi or lo <= hi:
        h = check(m, lo, hi)
        if h:
            yield lo, hi, h
            return
        a, b = lo, lo + 1
        assert check(m, lo, a), (m, lo)
        while (not hi or b <= hi) and check(m, lo, b):
            a, b = b, 2 * b - lo
        if hi:
            b = min(b, hi)
        while b > a + 1:
            j = (a + b) // 2
            if check(m, lo, j):
                a = j
            else:
                b = j
        yield lo, a, check(m, lo, a)
        lo = a + 1


def theorem(m, idx, rows):
    start = rows[0][0]
    _, end, final = rows[-1]

    def code(h):
        return "⟨" + ",".join(map(str, h)) + "⟩"

    entries = ",\n      ".join(f"({j},{code(h)})" for _, j, h in rows[:-1])
    return f"""theorem part{m}_{idx} : Covers {m} {start} {end} := by
  apply runs_ok (last := {code(final)})
    (l := [{entries}]) (by decide) (by decide)
  decide +kernel
"""


def lean(m, rows, chunk=10):
    names = []
    src = """import Erdos1020General.SectionSeries

/-! Generated from the rational hints by sectiontests.py. Each consecutive
group is checked in the kernel. A final zero covers every remaining rank. -/

namespace Erdos1020.Slice.Ordered.Sections.Ranks

set_option maxHeartbeats 4000000

"""
    for i in range(0, len(rows), chunk):
        idx = i // chunk
        src += theorem(m, idx, rows[i : i + chunk]) + "\n"
        names.append(f"part{m}_{idx}")
    term = names[0]
    for name in names[1:]:
        term = f"({term}).join {name}"
    src += f"""theorem row{m} : Covers {m} 3 {rows[-1][1]} :=
  {term}

#print axioms row{m}
end Erdos1020.Slice.Ordered.Sections.Ranks
"""
    return src


def negative_control():
    h, t = signs(inputs(6, band(15, 15)), ROWS[6][1:], coarse=True)
    # The price test is divided by x = 1/6 here for comparison.
    slack = min(-(-t[i]).lower() * 6 for i in [17, 20])
    assert slack < Fraction(-126, 10000)
    print(
        "PASS coarse test fails at 6 15, lower price bounds",
        *h,
        "normalized slack at most",
        slack,
    )


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument(
        "--out", type=Path, help="write new modules instead of comparing their bytes"
    )
    args = parser.parse_args()
    root = args.out or Path(__file__).resolve().parents[3] / "src/Erdos1020General"
    if args.out:
        root.mkdir(exist_ok=True, parents=True)
    negative_control()
    count = 0
    worst = None
    for m in ROWS:
        rows = list(pick(m))
        want = 3
        for lo, hi, h in rows:
            assert want == lo and (hi == 0 or lo <= hi)
            want = hi + 1
            g, tests = signs(inputs(m, band(lo, hi)), ROWS[m][1:])
            assert g == h and len(tests) == 23 and all(t.positive() for t in tests)
            item = min((t.lower(), m, lo, hi, i) for i, t in enumerate(tests))
            worst = min(item, worst) if worst else item
        assert rows[-1][1] == ROWS[m][0]
        path = root / f"SectionCells{m:02}.lean"
        data = lean(m, rows).encode()
        if args.out:
            path.write_bytes(data)
        if path.read_bytes() != data:
            raise ValueError(f"{path} differs")
        print(
            "PASS", path.name, len(rows), "intervals, last", *rows[-1][:2], flush=True
        )
        count += len(rows)
    assert count == 587
    print("PASS intervals", count, "tests", count * 23, "minimum lower bound", *worst)


if __name__ == "__main__":
    main()
