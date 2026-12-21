"""A thirteen-row restriction of far and exact obstructions to extending it.

Only the original row and moment IDs appear in the numerical tests.
"""
from collections import defaultdict
from fractions import Fraction as Q
from check import at_point, system


WEIGHTS = {
    3: [212520, 85560, -193200, 113850, 48645, -128340, 91080,
        48645, 128340, 91080, 223200, 28929, 84350],
    4: [0, 77422125, -154844250, 77422125, 232266375, 340657350,
        376787675, 232266375, 622473885, 427370130, 203806680,
        44072764, 125703600],
    5: [0, 6541666560, -11893939200, 5946969600, 29437499520, 58874999040,
        56942233920, 29437499520, 84419936640, 63801522720, 17054856000,
        4747402029, 12539718100],
    6: [0, 17344530, -32211270, 16105635, 104067180, 256451265,
        241325973, 104067180, 332377830, 265754520, 48416940, 15108408, 39258100],
    7: [0, 352455792150, -640828713000, 299053399400, 2643418441125,
        6995713450250, 6457875066125, 2643418441125, 8582527406250,
        7024594336125, 981903249600, 329937175612, 846190672800],
}


TRIALS = {
    (8, 3): [10000, 7423, 3107, 2099, 4582, 1180, 2858, 2278, 1155],
    (9, 3): [10000, 7468, 3103, 2088, 4571, 1185, 2882, 2303, 1164],
    (3, 4): [10000, 6370, 2968, 1826, 4279, 1062, 2164, 1867, 882],
    (4, 4): [1000, 699, 312, 177, 423, 118, 259, 206, 109],
    (5, 4): [1000, 716, 312, 174, 419, 121, 271, 213, 115],
    (20, 4): [1000, 728, 293, 167, 409, 116, 283, 234, 115],
}


def restriction(k, r):
    assert 3 <= k <= 24 and 3 <= r <= 23
    s, caps, *_ = system("far", "four" if k <= 4 else "grid")
    extra = 0 if k <= 4 else 130
    ids = [6] + [j+extra for j in (16, 17, 18, 38, 51, 53)]
    cuts = [(s.blocks[j][1], s.blocks[j][2]) for j in ids]
    assert [s.blocks[j][0] for j in ids] == [
        "total energy", "linear", "base lower", "base upper",
        "residual h", "range", "range"]
    assert [d for _, d in cuts] == [1, 2, 2, 2, 6, 3, 3]
    rows = [i+j for i, d in cuts for j in range(3 if d == 2 else 1)]
    assert rows == [6] + [i+extra for i in [*range(16, 25), 1853, 2026, 2038]]
    cols = sorted({j for i, j, h in s.indices if i in rows})
    assert cols == [0, 4, 5, 45, 46, 47, 48, 50, 52 if k <= 4 else 107]
    values = s.graph.evaluate(at_point(k, r))
    total = defaultdict(Q)
    for i, j, h in s.indices:
        if i in rows:
            total[i, j] += values[h]
    return cuts, rows, cols, [caps[j] for j in cols], [[total[i, j] for j in cols] for i in rows]


def dot(u, v):
    return sum(x*y for x, y in zip(u, v, strict=True))


def psd(z, dual):
    assert len(z) == 13
    mins = [z[i] for i in (0, 1, 3, 4, 6, 7, 9, 10, 11, 12)]
    for i in (1, 4, 7):
        a, b, c = z[i:i+3]
        mins.append((4 if dual else 1)*a*c-b*b)
    return min(mins)


def run():
    for k, w in WEIGHTS.items():
        cuts, rows, cols, caps, data = restriction(k, 3)
        score = [dot(w, col) for col in zip(*data)]
        assert psd(w, True) >= 0 and score[0] < 0 and not any(score[1:])
        assert caps[0] == 1
        print("PASS dual", k, 3, "constant", score[0], "other coefficients zero")
        corrupted = w[:]
        corrupted[10] += 1
        assert any(dot(corrupted, col) for col in list(zip(*data))[1:])
        if k in (3, 5):
            print("  blocks", cuts, "rows", rows, "columns", cols, "caps", caps)
    for (k, r), nums in TRIALS.items():
        _, _, _, caps, data = restriction(k, r)
        u = [Q(t, nums[0]) for t in nums]
        assert u[0] == 1 and u[1] >= Q(1, 1000)
        assert all(abs(v) <= cap for v, cap in zip(u, caps, strict=True))
        minimum = psd([dot(row, u) for row in data], False)
        assert minimum > 0
        print("PASS feasible", k, r, "least principal minor", minimum)
    print("PASS five duals, five changed weights detected, six feasible restrictions")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    run()
