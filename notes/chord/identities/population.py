"""The sampling law in ordinary (not reciprocal) parameters.

Attach each factor of a product to a draw position. For j occupied
positions the inclusion weight is (size)_j / (population)_j. Compute
the sum over distinct labels by taking one label freely and explicitly
removing one equality with each of the other, already distinct labels.
"""

from collections import Counter
from functools import cache, cached_property
from math import prod

from formal import P, ONE, ZERO, atom, local, pol, falling, m, r, b, B, bt, Bt


def memo(f):
    return cached_property(lambda self: cache(f.__get__(self)))


def merge(p, i, d):
    return tuple(sorted(p[:i] + (p[i] + d,) + p[i + 1 :]))


@cache
def occupy(exps):
    if not exps:
        return {(): 1}
    ans = Counter()
    for p, n in occupy(exps[:-1]).items():
        ans[tuple(sorted((*p, exps[-1])))] += n
        for i in range(len(p)):
            ans[merge(p, i, exps[-1])] += n
    return ans


@cache
def distinct(exps):
    if not exps:
        return {(): 1}
    d, p = exps[0], exps[1:]
    ans = Counter()
    for z, a in distinct(p).items():
        ans[tuple(sorted((d, *z)))] += a
    for i in range(len(p)):
        for z, a in distinct(merge(p, i, d)).items():
            ans[z] -= a
    return ans


def full_sample(exps, size, population, power):
    weights = {}
    for p, n in occupy(exps).items():
        w = n * falling(size, len(p)) / falling(population, len(p))
        for q, a in distinct(p).items():
            weights[q] = weights.get(q, ZERO) + w * a
    return sum((c * prod(map(power, q), start=P(1)) for q, c in weights.items()), P())


def X(d):
    return local("X", d) if d else r


def Y(d):
    return local("Y", d) if d else r - 1


G, H, U, J, ci, Z, cj, C = (local(z) for z in ("G", "H", "U", "J", "i", "mark", "neighbor", "site"))
A, a = 1 - B, 1 - b
k, t = m + 1, r - 1
N = k * r - 1
outside = N - m
T = A * G + B * H
rho = r / (N - r)
s = r * (N - r) / (N * (N - 1))
s0 = m * s
tau = m / outside
fac = (N - 1) / (N - r)


def avoid(weight, size):
    # Solve weight = D / (1 - F + D) with F = size D/(size-1).
    D = weight * (size - 1) / (size - 1 + weight)
    return D, D * size / (size - 1)


D, E = avoid(b, r)
Dm, Fm = avoid(B, r)
d, phi = avoid(bt, t)
dt, ft = avoid(Bt, t)
e, v = atom("e"), atom("v")
g, h = a + b * e, a * (1 - e)
mu = A * g + B * h
u = (A - mu) / (rho * b)
count_prob = ((D, D * m * r / (outside - r + 1)), (E, E * m * t / (outside - t + 1)))
assert count_prob[0][1] == E
scales = (a / b, ONE)
prices = tuple(scale * line[1] for scale, line in zip(scales, count_prob))
point_prices = (A / b, B * (N - r) / (b * (N - t)))
u0, u1, t0, t1, p0, p1 = (atom(z) for z in ("z0", "z1", "t0", "t1", "p0", "p1"))
losses = (a / b * (1 - D - g + D * u0), 1 - E - h + E * u1)
mass = (1 - Bt) * u0 + Bt * u1
gain = (1 - E) * u0 + E * u1
assert sum(losses) == gain
sep, z = atom("sep"), atom("z")
c0 = fac * (1 - mu) / b
j0 = fac * (mu - (A + B / r) * h * N / (N - t)) / b
cp = fac * (1 - mu - B * (1 - h) * N / (r * (N - t))) / b
e_star = E - D
# Compute the star projection from the conditional mean of its score.
ref = (1 - D) - B * E / r
slope = fac * (1 - B * E / (r * (r * m / N)) - ref) / b
v_star = s * (m * slope**2 + outside * (m * slope / outside) ** 2)


def site(d, group=None):
    """s times a power sum, including degree zero without rescaling."""
    if group == "marks":
        return atom("top", d) if d else P(s0)
    if group == "outside":
        return site(d) - site(d, "marks")
    assert group is None
    if d == 0:
        return P(s * N)
    if d == 1:
        return P()
    if d == 2:
        return v
    return atom("power", d)


def site_value(poly, group=None, local_key="site"):
    def at(monomial):
        assert all(t == ("@" + local_key,) for t in monomial)
        return site(len(monomial), group)

    return pol(poly).apply(at)


q = site(1, "marks") / s0
center = site(1, "outside") / (s * outside)
Vm = site_value((C - q) ** 2, "marks")
Va = site_value((C - center) ** 2, "outside")
assert center == -tau * q and Vm + Va + s0 * q**2 + s * outside * center**2 == v


@cache
def draw(p, layer=0, hits=None):
    if hits is None:
        return full_sample(p, r - layer, N, lambda d: site(d) / s)
    return full_sample(p, r - layer - hits, outside, lambda d: site(d, "outside") / s)


@cache
def off(p):
    return full_sample(p, r, N - r, lambda d: site(d) / s - X(d))


def product(exps, fn):
    return prod(map(fn, exps), start=P(1))
