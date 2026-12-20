"""Integer boxes covering 3 <= d <= r, including d = r."""
from fractions import Fraction as Q
from math import prod
import sys

from intervals import I, Weights, positive_definite
from three_matrix import matrix


def accepts(w,x,y,z,u):
    s = ((1-y)*(2-y)/2).sqrt()
    try:
        return positive_definite(matrix(w,x,y,z,u,s))
    except ArithmeticError:
        return False


def fixed(d):
    weights = Weights(d)
    z = I.box(Q(1,d))
    def visit(a,b,h=0):
        if h>40:
            raise ArithmeticError((d,a,b))
        # The first factor increases, the second is constant, and all
        # subsequent factors decrease on [0,1/d].
        def ratio(first,rest):
            return prod((1-i*v)/(2-(i+1)*v) for i,v in enumerate([first]+[rest]*(d-1)))
        u = I.box(ratio(a,b),ratio(b,a)) * (-1)**d
        if accepts(weights.enclose(a,b), I.box(a,b), I.box(d*a,d*b), z, u):
            return 1
        mid = (a+b)/2
        return visit(a,mid,h+1)+visit(mid,b,h+1)
    count = visit(Q(0),Q(1,d))
    print("PASS d",d,"intervals",count,flush=True)
    return count


def high(D=12):
    assert D>=3
    weights = Weights(D)
    u = I.box(-Q(1,2**D),Q(1,2**D))
    def visit(a,b,c,d,h=0):
        if h>45:
            raise ArithmeticError((a,b,c,d))
        x = I.box(a*c,b*d)
        if accepts(weights.enclose(a*c,b*d),x,I.box(a,b),I.box(c,d),u):
            return 1
        if (b-a)*(1+D*d) > (d-c)*(1+D*b):
            mid = (a+b)/2
            return visit(a,mid,c,d,h+1)+visit(mid,b,c,d,h+1)
        mid = (c+d)/2
        return visit(a,b,c,mid,h+1)+visit(a,b,mid,d,h+1)
    count = visit(Q(0),Q(1),Q(0),Q(1,D))
    print("PASS d >=",D,"rectangles",count,flush=True)
    return count


def run():
    return sum(fixed(d) for d in range(3,12)) + high()


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    if len(sys.argv)==1:
        run()
    else:
        for arg in sys.argv[1:]:
            high() if arg=='high' else fixed(int(arg))
