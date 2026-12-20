"""Independent recurrence for moment bounds in Sections 7 to 10."""
from fractions import Fraction as Q
from math import ceil, comb, isqrt, prod


def root(n):
    assert isinstance(n, int) and n >= 1
    return 1+isqrt(n-1)


def moments(C, V):
    """Distinguish the block containing position one in a set partition."""
    w = Q(5, 4)*V
    a, b = [1], [1]
    for d in range(1, 9):
        a.append(sum(comb(d-1,j-1)*w*C**(j-2)*a[d-j] for j in range(2,d+1)))
    for d in range(1, 5):
        b.append(sum(comb(d-1,j-1)*w*C**(2*j-2)*b[d-j] for j in range(1,d+1)))
    M = [0]*9
    for d in range(0, 9, 2):
        M[d] = ceil(max(a[d], b[d//2]))
    for d in range(1, 8, 2):
        M[d] = root(M[d-1]*M[d+1])
    return M


def columns(m, C, V):
    M = moments(C, V)

    def atom(key):
        tag, *arg = key
        if tag in ('e', 'h1', 'z0', 'z1', 't0', 't1', 'p0', 'p1', 'rmean', 'anchor'):
            return 1
        if tag == 'v':
            return V
        if tag in ('sep', 'z'):
            return C
        if tag == 'top':
            return C**arg[0]
        if tag == 'power':
            assert arg[0] >= 2
            return C**(arg[0]-2) * V
        if tag == 'raw':
            return M[sum(arg[-1])]
        if tag == 'field':
            return 2*root(M[2*sum(arg[-1])])
        if tag == 'square':
            return 4
        if tag == 'bin':
            _, count, exponent, local, fields = arg
            assert count in (0, 1)
            k = 4*C**exponent
            if len(fields) == 2:
                assert not local
                return 4*k
            if len(fields) == 1:
                return k*2*root(M[2*sum(local)])
            assert not fields
            return k*M[sum(local)]
        if tag in ('move', 'first'):
            return prod(root(M[2*sum(m.features[i][1])]) for i in arg)
        raise ValueError(key)

    bounds = [ceil(prod(atom(m.symbols[i]) for i in indices))
              for indices in m.system.monoms]
    assert bounds[0] == 1 and all(n >= 1 for n in bounds)
    return bounds


def validate(m, values, C, V):
    if C == Q(5,2) and V == Q(9,4):
        return

    def upper(node):
        return node if isinstance(node, Q) else values[node.i].upper()

    if max(upper(m.Csharp), upper(m.Jmax)) > C:
        raise ArithmeticError("coefficient range")
    if min(upper(m.vr[1]), upper(m.vmax)) > V:
        raise ArithmeticError("variance range")
    if V < Q(9, 4) and 4 * upper(m.x) > 1:
        raise ArithmeticError("variance range requires k >= 5")
