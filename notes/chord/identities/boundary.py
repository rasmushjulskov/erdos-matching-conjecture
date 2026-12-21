"""Sum a symmetric integrand in the two deleted-point coordinates.

For a field use the transport identity before expanding its last term.
This matches the statement of ChordContraction in the Lean sources.
"""

from functools import cache

from formal import basis
from population import cj, ci, X, Y, H, U, T, A, b, r, N, t, s, rho, product, site
from expect import integration as avg
from tests import FEATURES
from spectral import joint


@cache
def after_insertion(p, j, field):
    # E[H P_p(Y) c_i^j U(X)^field], with j>0.
    flag = H * product(p, Y)
    unused = site(j) / s - Y(j)
    if not field:
        return avg(flag * unused) / (N - t)
    charged = (A - T) * X(j) / (rho * b)
    f = FEATURES.index(("h", p))
    g = FEATURES.index(("p", (j,)))
    u = FEATURES.index(("t", (j,)))
    mixed = (A * joint(f, g, "move") - joint(f, u, "move")) / b
    return (avg(flag * unused * U) - avg(flag) * avg(charged) + mixed) / (N - t - r)


@cache
def deleted(p, j, field, expand_zero=False):
    if not j and not expand_zero:
        return avg(H * product(p, X) * (U if field else 1))
    row = product(p, lambda a: Y(a) + ci**a) * ci**j

    def contract(terms):
        exps = tuple(i[1] for i in terms if i[0] == "@Y")
        d = terms.count(("@i",))
        if not d:
            return avg(H * product(exps, Y) * (U if field else 1))
        return after_insertion(exps, d, field)

    return row.apply(contract)


def flux(z, field):
    def value(terms):
        d = terms.count(("@i",))
        j = terms.count(("@neighbor",))
        p = tuple(i[1] for i in terms if i[0] == "@X")
        assert len(terms) == len(p) + d + j
        # The neighbor is summed, the deleted point is averaged.
        return deleted(tuple(sorted((*p, j))), d, field) if j else r * deleted(p, d, field)

    return ((cj - ci) * z).apply(value)


class Boundary:
    def boundary(self):
        for p in basis(3):
            if p:
                self.equal("insertion", deleted(p, 0, True) - deleted(p, 0, True, True))
        c, j = self.Cu, self.Ju
        vec = [1, X(1), ci + cj, X(2), X(1) ** 2, (ci + cj) * X(1)]
        for field in (False, True):

            def op(w):
                return flux(w, field)

            self.gram("boundary " + str(field), vec[:3] if field else vec, op)
            for weight in [
                (ci - cj) ** 2,
                (c - ci) * (c - cj),
                (j + ci) * (j + cj),
                (c - ci) * (j + cj) + (c - cj) * (j + ci),
            ]:
                self.gram("boundary cap", vec[:1] if field else vec[:2], op, weight)
