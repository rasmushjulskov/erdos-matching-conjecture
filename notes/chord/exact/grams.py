"""Read the untrusted factors and construct integer polynomial Gram matrices."""
from fractions import Fraction as Q
from operator import mul
from struct import iter_unpack

from dyadic import powers


# Any rounding rule is admissible. Use round to nearest with ties to even.
F = 1 << 56


def scale(bits, multiplier):
    """Decode one binary64 hint as an integer times a power of two."""
    exp = (bits >> 52) & 2047
    if exp == 2047:
        raise ArithmeticError("nonfinite hint")
    num = bits & ((1 << 52) - 1)
    if exp:
        num += 1 << 52
    if not num:
        return 0
    shift = max(1,exp) - 1075
    a, b = num * multiplier.numerator, multiplier.denominator
    if shift < 0:
        b <<= -shift
    else:
        a <<= shift
    q, rem = divmod(a,b)
    if 2*rem > b or (2*rem == b and q % 2):
        q += 1
    return -q if bits >> 63 else q


def pack_gram(R, n, dim, deg):
    """Return the lower triangle in powers(dim, 2*deg) order.

    Encode z^i w^j as B^(i+(2*deg+1)*j) for a sufficiently large
    power of two B. For each coefficient in a dot product, each
    monomial of its first operand has at most one partner in each
    summand. Consequently n*len(src)*max_entry^2 bounds its magnitude.
    """
    src, dst = powers(dim, deg), powers(dim, 2*deg)
    stride = 2*deg+1
    maximum = max(abs(z) for block in R for z in block)
    bound = n*len(src)*maximum**2
    width = bound.bit_length()+1
    base = 1 << width
    half = base >> 1
    assert bound < half
    encoded = [0]*(n*n)
    for (i,j),block in zip(src,R):
        offset = (i+stride*j)*width
        for t, z in enumerate(block):
            encoded[t] += z << offset
    rows = [encoded[i:i+n] for i in range(0,n*n,n)]
    slots = sorted((i+stride*j, k) for k,(i,j) in enumerate(dst))
    assert len({q for q,k in slots}) == len(slots)
    for i, row in enumerate(rows):
        for j in range(i+1):
            value = sum(map(mul, row, rows[j]))
            data, at = [0]*len(dst), 0
            for pos, k in slots:
                skip = (pos-at)*width
                if skip:
                    assert value % (1 << skip) == 0
                    value >>= skip
                digit = ((value + half) & (base-1)) - half
                assert abs(digit) <= bound
                data[k] = digit if i==j else 2*digit
                value = (value-digit) >> width
                at = pos+1
            assert value == 0
            yield data


def weights(s, payload, dim, degree, fraction=Q(1)):
    """Equality rows are arbitrary. Scalar inequalities use one square."""
    src = powers(dim,degree)
    needed = sum(max(n*n,1) for _,_,n in s.blocks)*len(src)
    if len(payload) != 8*needed:
        raise ArithmeticError("factor lengths")
    words = (a[0] for a in iter_unpack("<Q",payload))
    out = []
    multipliers = [F*fraction**i for i,j in src]
    for _, first, n in s.blocks:
        assert len(out) == first
        if n == 0:
            row = [scale(next(words), F*a) for a in multipliers]
            out.append(row + [0]*(len(powers(dim,2*degree))-len(row)))
        else:
            blocks = [[scale(next(words), a) for _ in range(n*n)] for a in multipliers]
            out.extend(pack_gram(blocks,n,dim,degree))
    assert len(out) == s.nrows and next(words, None) is None
    return out
