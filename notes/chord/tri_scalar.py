"""Rational comparisons for the alternative induction at k=3."""
from fractions import Fraction as Q
from math import comb


def point3(r):
    assert r >= 3
    y, B = Q(1,r), Q(1,2)
    b = Q(4*r-2,9*r-4)
    return dict(x=B,y=y,b=b,B=B,bt=Q(4*r-6,9*r-13),Bt=B,change=(B-b)*(2-y))


def coefficients(f, d):
    """Expand a polynomial of degree at most d in powers of t-2."""
    values = [f(Q(i+2)) for i in range(d+1)]
    poly, basis = [0]*(d+1), [Q(1)]
    for i in range(d+1):
        for j,c in enumerate(basis):
            poly[j] += values[0]*c
        values = [b-a for a,b in zip(values, values[1:])]
        basis = [(a-i*b)/(i+1) for a,b in zip([0]+basis,basis+[0])]
    assert all(isinstance(z,Q) and z.denominator==1 and z>0 for z in poly)
    return tuple(map(int,poly))


def block(t):
    Y = 1/t
    H, D = (1+Y)/(1-Y/2), (1+Y/2)/(1-Y)
    w, L = Q(5,16), Q(13,16)**2
    a, b = L-w*w/H, L*D-w*w
    c = (1-2*w+(H-1)/2)/2
    A = 4*(t+1)*t/((2*t-1)*(2*t-2))
    B = 4*t*(t-1)/(2*t*(2*t-1))
    C = 4*(t-1)*(t-2)/((2*t+1)*2*t)
    return (512*(t+1)*(2*t-1)*(a-c),
            262144*(t-1)*(t+1)*(2*t-1)*(a*b-c*(a+b)),
            t*(2*t-1)**2*(2*t+1)*(4-(A+B)*(B+C)))


def check():
    if not __debug__:
        raise RuntimeError("Assertions required")
    # Clique comparison at e=13/25, then the two energy comparisons.
    a = Q(13,25)
    assert Q(7,24)-3*Q(3,46)**2 > 0
    assert (Q(5,9)/3)*(1-Q(4,7)*(1-a)) > a/4
    clique = 3*a/8+Q(5,92)+Q(1,324)-Q(1,4)
    def energy(e):
        return Q(3,800)+Q(11,100)*e
    gaps = [(1-e)*(7*e/24+Q(5,108)-Q(1,16))-energy(e) for e in (Q(1,8),a)]
    corr = Q(79,144)**3-Q(1,32)-(Q(15,7)*Q(3,5)+Q(9,25))*(energy(Q(1,8))+Q(1,16))
    assert min(clique,corr,*gaps)>0 and (1-a)*Q(5,9)>Q(33,125)
    print("clique, concave endpoints, opposite correlation",clique,*gaps,corr)
    # First two numerators have degrees 2 and 3. For the last,
    # cancel t-1 in the product. The leading quartic terms cancel.
    for j,d in enumerate((2,3,3)):
        v = coefficients(lambda t:block(t)[j],d)
        assert v == ((801,1494,384),(5787,413586,306432,55296),
                     (80,188,136,32))[j]
        print("degree comparison",j+1,"ascending coefficients",*v)
    assert Q(13,16)**2 < Q(2,3)
    # R_1^+, R_2^+ per unit of pi, then test pi <= 1/25.
    L, q, O = Q(37,16), Q(1,25), Q(2,3)
    for C,J in [(Q(14,9),Q(7,6)),(Q(11,8),Q(5,4))]:
        S = 1-L*C*q
        signs = S, L*S-O*C, S*S-O*(1-q)*(J-q*C*C)
        assert min(signs)>0 and C*C>=J
        print("selector C,J =",C,J,"strict margins",*signs)
    # Direct substitution from binomial probabilities at low ranks.
    for t in range(2,101):
        r = t+1
        data = point3(r)
        for k,d,key in [(3,r,'b'),(2,r,'B'),(3,t,'bt'),(2,t,'Bt')]:
            D = Q(comb(k*(d-1),d),comb(k*d-1,d))
            assert data[key] == D/(1-D/(d-1))
        E = Q(comb(3*t,t),comb(3*t+2,t))
        v0, v1 = Q(t,t+1)/(1-E), Q(2*t+1,2*t)/E
        assert v1>=v0 and E<=Q(15,28)
        F = Q(comb(2*t-2,t-1),comb(2*t-1,t-1))
        assert F==Q(t,2*t-1) and F*F<=Q(1,2)
        J = max(1,2*(1-E))*v1/2
        C = 2*F*J
        assert J == max(Q(9,8)+Q(1,4*t*(t+1)),Q(5*t+3,4*(t+1)))
        assert (C<=Q(14,9) and J<=Q(7,6)) if t==2 else (C<=Q(11,8) and J<=Q(5,4))
    assert Q(13,14)*q > Q(1,30)
    assert Q(3,2)*Q(4,7)/Q(3,7) < Q(5,2)
    assert Q(3,2)/(4*Q(3,7)**2) < Q(5,4)*Q(9,4)
    assert (1/(2*Q(3,7)))**2 + (2*Q(3,46)/Q(3,7))**2 < 4
    print("PASS three-row comparisons and 99 binomial checks")


if __name__ == '__main__':
    check()
