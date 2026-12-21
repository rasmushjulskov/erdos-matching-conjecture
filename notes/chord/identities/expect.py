"""Integrate local products, including conditional rows and insertions.

Each undecomposed global moment keeps its name. No equations are
looked up in the generator. The joint space uses H as the Boolean
threshold flag and GH=H.
"""

from functools import cache

from formal import atom, pol
from population import (
    H,
    U,
    J,
    ci,
    Z,
    T,
    X,
    Y,
    product,
    site,
    draw,
    off,
    count_prob,
    r,
    N,
    s,
    s0,
    outside,
    b,
    B,
    A,
    g,
    h,
    mu,
    u,
    rho,
    u0,
    u1,
    t0,
    t1,
)


def integration(poly, layer=0, hits=None):
    """The layer determines the conditioning event, also for a field on X."""
    if hits == 2:
        # Unnormalized contribution with at least two marks.
        return integration(poly, layer) - sum(
            count_prob[layer][j] * integration(poly, layer, j) for j in (0, 1)
        )
    return pol(poly).apply(lambda terms: local_integral(layer, hits, terms))


@cache
def local_integral(layer, hits, terms):
    marks = terms.count(("@mark",))
    fields = tuple(a[0][1:] for a in terms if a in (("@J",), ("@U",)))
    upper = tuple(i[1] for i in terms if i[0] == "@X")
    lower = tuple(i[1] for i in terms if i[0] == "@Y")
    flag = terms.count(("@H",))
    success = terms.count(("@G",))
    assert len(terms) == len(fields) + marks + len(upper) + len(lower) + flag + success
    assert not marks or hits == 1
    if hits is not None:
        assert not (lower if layer == 0 else upper)
        if layer:
            assert not success
            kind = "h" if flag else "o"
        else:
            kind = "w" if flag else "g" if success else "p"
        return trace(kind, hits, marks, upper + lower, fields)
    if upper and lower:
        assert flag and not fields
        return inserted(upper, lower)
    assert not lower or not success or flag
    kind = ("h" if lower else "w") if flag else "g" if success else "o" if lower else "p"
    p = upper + lower
    if not fields:
        return raw(kind, p)
    if len(fields) == 1:
        return field(kind, p, fields[0])
    assert len(fields) == 2 and not p
    if kind == "w":
        return atom("square", "w", *fields)
    if kind == "g":
        return atom("square", "v", *fields) + atom("square", "w", *fields)
    assert kind == "p"
    return sum(atom("square", state, *fields) for state in "wvd")


@cache
def raw(kind, p):
    if kind in ("p", "o"):
        return draw(p, int(kind == "o"))
    if not p:
        return g if kind == "g" else h
    if kind == "w":
        return inserted(p, ())
    if kind == "g" and len(p) == 1:
        # <T - mu, P_j> = b s sum c_i^{j+1}.
        return (b * site(p[0] + 1) + mu * draw(p) - B * inserted(p, ())) / A
    assert kind in ("g", "h")
    return atom("raw", kind, p)


@cache
def field(kind, p, tag):
    if kind == "o":
        # Conditional on X the deleted point is uniform in X.
        expr = product(p, lambda j: X(j) - ci**j)

        def integrate(terms):
            n = terms.count(("@i",))
            point = X(n) / r
            return integration(
                point * product((i[1] for i in terms if i[0] == "@X"), X) * (U if tag == "U" else J)
            )

        return expr.apply(integrate)
    if kind == "p":
        # Move the disjoint average to the powers. The terms of off(p)
        # with no X-dependence vanish against the centred indicator.
        if tag == "U":
            return u * draw(p) - integration((T - mu) * off(p)) / (rho * b)
        return -integration((H - h) * off(p)) / rho
    if kind == "g" and not p and tag == "J":
        # <T,J> = <H, b(U-u)>.
        return integration(H * (b * (U - u) - B * J)) / A
    if kind == "h" and not p:
        kind = "w"
    assert kind in ("h", "w", "g")
    return atom("field", kind, tag, p)


@cache
def trace(kind, hits, marks, p, fields):
    if kind == "g":
        return trace("p", hits, marks, p, fields) - trace("d", hits, marks, p, fields)
    if not fields:
        if kind in ("p", "o"):
            layer = int(kind == "o")
            if not hits:
                return draw(p, layer, 0)
            expr = Z**marks * product(p, lambda j: Y(j) + Z**j)

            def value(terms):
                z = terms.count(("@mark",))
                exps = tuple(i[1] for i in terms if i[0] == "@Y")
                return site(z, "marks") / s0 * draw(exps, layer, 1)

            return expr.apply(value)
        if kind == "w":
            return inserted(p, (), hits, marks)
        if not p and not marks:
            if kind == "d":
                return t0 if hits else 1 - u0
            assert kind == "h"
            return 1 - t1 if hits else u1
    return atom("bin", kind, hits, marks, p, fields)


@cache
def inserted(upper, lower, hits=None, marks=0):
    """H(Y) times the given powers, by adding one point to Y."""
    expr = Z**marks * product(lower, Y) * product(upper, lambda j: Y(j) + ci**j)

    def integrate(terms):
        exps = tuple(i[1] for i in terms if i[0] == "@Y")
        j = terms.count(("@i",))
        z = terms.count(("@mark",))
        f = H * product(exps, Y)
        if hits is None:
            # S_j/s - P_j(Y), also correct at j=0.
            return integration(f * (site(j) / s - Y(j))) / (N - r + 1)
        pool = site(j, "outside") / s - Y(j) + hits * Z**j
        ext = integration(f * Z**z * pool, 1, hits) / (outside - (r - 1 - hits))
        if hits == 0:
            return ext
        chosen_mark = integration(f, 1, 0) * site(z + j, "marks") / s0
        return ((r - 1) * ext + chosen_mark) / r

    return expr.apply(integrate)
