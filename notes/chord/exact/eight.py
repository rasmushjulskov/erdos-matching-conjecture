"""An example on the original 56 triples. All comparisons are exact."""
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import re

from pocket import restriction, dot, psd


def product(a, b):
    cols = list(zip(*b, strict=True))
    return [[dot(row, col) for col in cols] for row in a]


def minus(a, n):
    return [[entry - (n if i == j else 0) for j, entry in enumerate(row)]
            for i, row in enumerate(a)]


def spectra():
    # M = 12 D - 3 I on the centered space. W is the incidence matrix.
    x = list(map(frozenset, combinations(range(8), 3)))
    y = list(map(frozenset, combinations(range(8), 2)))
    w = [[int(v <= u) for v in y] for u in x]
    b = product(list(zip(*w)), w)
    m = [[-3*(u == v) - 2*u.isdisjoint(v) for v in x] for u in x]
    assert len(x) == 56 and len(y) == 28
    assert all(sum(row) == -23 for row in m)
    assert all(sum(row) == 18 for row in b)
    assert product(minus(product(m, m), 81), minus(m, -1)) == [[-176]*56]*56
    assert product(minus(b, 10), minus(b, 4)) == [[4]*28]*28
    print("PASS 56 triples, 28 pairs and two integer matrix identities")
    for v in y:
        other = [u for u in x if v.isdisjoint(u)]
        assert len(other) == 20
        assert sum(u.isdisjoint(t) for u in other for t in other) == 20
        assert all(sum(t.isdisjoint(u) for t in other) == 1 for u in other)
        # Extend v to a triple and sample a disjoint triple.
        assert all(sum(v <= r and u.isdisjoint(r) for r in x) == 3 for u in other)
    print("PASS 28 complementary pairings and the conditional sampling law")


def formulas(e=Q(0), v=0, y=0, p=0, hu=0, gu=0, hj=0):
    # y = E[H(Y)L(Y)], p = squared norm of the first projection of the lift.
    b = Q(10, 23)
    g, h, u = 1-b+b*e, (1-b)*(1-e), -(1-e)/4
    cov = [g*(1-g), h*(1-g), Q(5, 9)*h*(1-h)]
    lin = [4*b*b*v - 4*b*Q(5, 6)*y + p, 2*b*Q(5, 6)*y - p, p]
    dis = [2*b*(gu-hu-e*u) + hj, 2*b*(hu-h*u) - hj, hj]
    energy = dot([1, 2, 1], cov)/4 - b*b*v
    lower = [(c-l)/2+d-l for c,l,d in zip(cov, lin, dis)]
    upper = [(c-l)/6-d+l for c,l,d in zip(cov, lin, dis)]
    residual = (dis[1]-Q(5, 3)*h*(g-Q(1, 2)))/(2*b)
    left, right = Q(67, 140), Q(61, 100)
    return [energy, *lin, *lower, *upper, residual, e-left, (e-left)*(right-e)]


def weights():
    def block(z):
        f = [Q(13, 10), 1-4*z, Q(9, 5)]
        assert f[0]*f[2] - f[1]**2/4 >= Q(9, 100)
        return f

    left, right = Q(67, 140), Q(61, 100)
    w = [*block(Q(1)), *(Q(3, 2)*t for z in [Q(1, 6), Q(-1, 2)] for t in block(z)),
         Q(80, 23), Q(13, 69)*(10-7*(left+right)), Q(91, 69)]
    assert all((6900*f).denominator == 1 for f in w)
    return [int(6900*f) for f in w]


def check_lean(w, ids):
    lean = Path(__file__).resolve().parents[3] / "src/Erdos1020General/PocketExample.lean"
    source = lean.read_text(encoding="utf-8").split("def factors :", 1)[1]
    factors = source.split(":= [", 1)[1].split("]", 1)[0].strip().split(",")
    terms = []
    for line in factors:
        kind, first, *args = line.split()
        assert kind in (".pair", ".single")
        value = [int(a.strip("()")) for a in args]
        if kind == ".pair":
            assert len(value) == 3
        else:
            assert len(value) == 2 and value[0] == (6 if first == "1853" else 3)
            value = value[1:]
        terms.extend((int(first)+i, v) for i, v in enumerate(value))
    assert terms == list(zip(ids, w, strict=True))
    assert [int(i) for i in re.findall(r"\.cons row([0-9]+)", source)] == ids
    print("PASS Lean factors and original row numbers")


def rows():
    _, ids, cols, _, a = restriction(3, 3)
    assert ids == [6, *range(16, 25), 1853, 2026, 2038]
    assert cols == [0, 4, 5, 45, 46, 47, 48, 50, 52]
    # The symbolic entries are affine in 1,v,y,e^2,e,p,hu,gu,hj.
    # Recover the constant, both coefficients in e, and the other unit columns.
    c, plus, minus_ = formulas(), formulas(Q(1)), formulas(Q(-1))
    e2 = [(a+b)/2-d for a,b,d in zip(plus, minus_, c)]
    e1 = [(a-b)/2 for a,b in zip(plus, minus_)]
    def basis(name):
        return [v-d for v,d in zip(formulas(**{name:Q(1)}), c)]
    recovered = list(zip(c, basis("v"), basis("y"), e2, e1, basis("p"),
                         basis("hu"), basis("gu"), basis("hj")))
    assert [list(line) for line in recovered] == a
    print("PASS 13 original rows, 9 moment coordinates, all 117 coefficients")
    w = weights()
    check_lean(w, ids[1:])
    assert psd([0]+w, True) >= 0
    got = [dot(w, col) for col in zip(*a[1:])]
    assert got == [Q(-949,4)]+[0]*8
    for i in range(len(w)):
        edited = w.copy()
        edited[i] += 1
        assert [dot(edited, col) for col in zip(*a[1:])] != got
    print("Weights", *w)
    print("PASS 12 nonzero multipliers, constant", got[0], "and 8 zero coefficients")
    print("REJECT 12 separate one-unit changes")
    return w


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    spectra()
    w = rows()
