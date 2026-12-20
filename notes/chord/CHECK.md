# Certificate semantics

The expressions in [the finite system](SYSTEM.md) are constructed with
[algebra.py](algebra.py). Its scalar graph uses integer or rational
constants, parameter inputs, addition, subtraction, multiplication and
inversion. A matrix entry is a sparse polynomial in a separate alphabet
of moments. The lower triangle is stored once.

Let $M_j(z)$ denote the symmetric matrices, including scalar nonnegative
constraints as matrices of size one. Write $q_i(z)=0$ for the equalities.
For arbitrary rectangular factors $R_j$ and arbitrary coefficients $a_i$,
every feasible assignment satisfies
$$
 0\le \sum_j\operatorname{tr}(R_j R_j^t M_j(z))+\sum_i a_i q_i(z)
      = d_0+\sum_{m\ne1}d_m m(z).
$$
Here $m$ runs over monomials. Each off-diagonal term has multiplicity two.
If $|m(z)|\le B_m$, a strictly negative upper bound
$d_0+\sum B_m|d_m|$ excludes feasibility.

[search.py](search.py) and [correct.py](correct.py) suggest weights from
a floating point cone solve and corrections to the dual linear equations.
No status, eigenvalue, optimizer output precision or stopping tolerance
is used in the implication above. [fixed.py](fixed.py) takes the proposed
factors as dyadic real numbers, forms their Gram matrices, and recomputes
the identity using Arb enclosures. The parameters come from binomial
coefficients over the rationals. A check must establish a strict sign.

## Bounds for the monomials

Here are the bounds implemented in [bounds.py](bounds.py). In general
$|c_i|\le 5/2$ since $f\le5/4$, $b\ge1/3$, $1/3\le\mu\le2/3$.
We may use $v\le9/4$. The checker accepts smaller bounds $C_0,V_0$
only after verifying the two point bounds and either the variance
estimate or the region endpoint in [SYSTEM](SYSTEM.md); whenever
$V_0<9/4$, both `bounds.py` and `exact/limits.py` also enforce
$4x\le1$ (i.e.\ $k\ge5$) on the parameter enclosure. Then
$|S_l|\le C_0^{l-2}V_0$ for $l\ge2$.

For $d=2,4,6,8$, put $w=5V_0/4$. Bound the expectation of $|L|^d$
by the sum of $w^j C_0^{d-2j}$ over partitions into $j$ blocks without
singletons of a $d$-set. Bound the expectation of $P_2^{d/2}$ by the
same summand over all partitions of a $d/2$-set. Indeed, sampling with
replacement increases convex moments of the sum by the coupling in
[FIRST](../boundary/FIRST.md). For independent draws the partitions
record equality of the draw positions in the expansion, and the number
of assignments of $j$ positions is at most $r^j$. The second moment
times $r$ is at most $fV_0$. This works on both layers.

Use the larger bound $M_d$, rounded up. For a product of local powers
of total degree $d$, each $|P_l|$ for $l\ge2$ is at most $P_2^{l/2}$.
Hölder therefore gives the same bound on the absolute expectation of
the product. Odd orders use Cauchy between the adjacent even orders,
with $M_0=1$.

The $L^2$ norm of $J$ is at most $1/2$. For $U$ its centred norm is
at most $1/(2b)$. To bound the mean, the product comparison in
[CLIQUE](../selector/CLIQUE.md) gives
$$
 \frac{B-b}{b}\le\left(1+\frac{B}{r-1}\right)
       \left(\exp\frac{x^2}{2(1-x)}-1\right)\le x^2 .
$$
For the final step use $\exp(t)\le1/(1-t)$, $x\le1/4$ and $B\le27/64$.
Thus $|u|\le x$ and $\|U\|_2\le2$. Mixed moments with one field
are bounded by $2\sqrt{M_{2d}}$, and with two fields and no local
powers by $4$. First-projection and disjoint bilinear forms use the
product of the two norm bounds since both operators have norm at most
one. All products of unknowns use products of bounds. Some of these
elementary bounds are also supplied to the numerical search as scalar
inequalities.

## Varying one parameter

Use $x=1/(k-1)$ and $y=1/r$. For fixed $k$ use
$$
 D(k,r)=\prod_{i=1}^{k-1}\left(1-\frac1{k-iy}\right).
$$
For fixed $r$ use $D(k,r)=\prod_{i=0}^{r-1}(1-y/(1+xyi))$.
The corresponding $D(k-1,r)$ replaces $x$ by $x/(1-x)$, so each
factor changes by $x^2 y^2 i/((1+xyi)(1-x+xyi))$. Telescope to
compute $(B-b)/\rho$ without division by $x$ at zero. In either
case $b=D/(1-D/(r-1))$.

Write the varying parameter as $m+ht$ with $|t|\le1$.
[segments.py](segments.py) computes Taylor coefficients through
order $d-1$ with ball arithmetic at $m$. It encloses the last
coefficient by computing the order $d$ coefficient with centre
$m+[-h,h]$ and the same slope $h$. This encloses the Lagrange
remainder divided by $t^d$ everywhere, including the continuous
extension at zero. A nonfinite enclosure invalidates the test.

In [curve.py](curve.py) the equality weights and matrix factors
are polynomials in $t$. Expand the full product with the enclosed
coefficients and keep every term, including all high degrees.
For $|t|\le u\le1$ each coefficient of order $j$ costs at most its
absolute bound times $u^j$, except for the signed constant term
$d_0(0)$. One optional improvement uses $v\ge1/1000$ wherever its
coefficient is proved negative throughout the interval. This test
applies pointwise for all admissible integer parameters in the interval.

## The two-parameter corner

Here $0<x,y\le1/24$, and we also need the value $Y=y/(1-y)$
for the two lower-rank parameters. In this section use $Y=y$ or
$y/(1-y)$ and write $r'=1/Y$. At integer arguments put
$$
 F_j(Y)=Y\sum_{i=0}^{r'-1}(iY)^j .
$$
Telescoping consecutive powers gives the polynomial recurrence
$$
 F_0=1,\qquad
 (j+1)F_j=1-\sum_{i<j}\binom{j+1}{i}Y^{j-i}F_i .
$$
Write $d=D(k,r')$, $D'=D(m,r')$. At the desired points
$$
 \log d=-\sum_{j\ge0}\frac{Y^j}{j+1}
  +\sum_{j\ge1}x^j W_j,qquad
 W_j=\frac{(-1)^{j+1}F_j(Y)}{j}\sum_{i=1}^j(1-Y)^{-i}.
$$
Indeed, expand the logarithms of $1-Y+xiY$ and $1+xiY$ in the
product for $d$. In this formula $D'$ replaces $x$ by $x/(1-x)$,
so
$$
 H=\frac{\log D'-\log d}{x^2}
 =\sum_{j\ge1} x^{j-1}W_j\sum_{i=1}^j(1-x)^{-i}.
$$
Use all terms through $j=25$. Since $0\le F_j\le1$ at the desired points,
the two omitted tails are bounded by $2\sum_{j\ge26}22^{-j}$ and
$24\sum_{j\ge26} j22^{-j}$, each below $2^{-90}$. In the second
bound we used $x/((1-x)(1-Y))\le1/22$. Likewise $|H|<2$. Put
$h=x^2 H$ so $|h|<1/200$. Compute $D'=d\exp h$ and
$(D'-d)/x^2=d H\sum_{j\ge0} h^j/(j+1)!$. In the last expression
use $j=0,\ldots,14$ and bound the series tail by $2^{-90}$.
[corner.py](corner.py) checks every tail comparison over the rationals.

We need no bound on derivatives of the omitted tails. For any one
integer parameter pair in a rectangle, choose independent *constants*
in the three stated error intervals to give exact equality there.
Throughout the Taylor calculation keep those constants fixed and
enclose all their possible values. Thus some member of the resulting
family agrees with the exact data at the desired point.

Map each box affinely to $[-1,1]^2$. Along the direction $(1,s)$
the order $j$ Taylor term is a polynomial of degree at most $j$ in
$s$. Interpolate its coefficients by interval matrix inversion on
$j+1$ distinct rational slopes. For the order $d$ remainder, enclose
the order $d$ coefficient on every segment direction and every centre
in the whole box by ball arithmetic. If its bound is $E$, its cost
at coordinates $(t,u)$ is at most $E\max(|t|,|u|)^d$ by applying
the one-variable remainder theorem along the segment from the centre.

[surface.py](surface.py) takes bivariate polynomial factors of degree
$p$ and forms their Gram matrices. In multiplying by the Taylor
coefficients of the input entries, use $t^i u^j\mapsto Z^{i+(d+2p)j}$.
The total degree is at most $d-1+2p$, so distinct monomials remain
distinct. After collecting coefficients, bound the polynomial
part of the residual as in the one-dimensional check. For the
remainder of a matrix entry with coefficient error $E$, multiply
$E$ by the sum of absolute coefficients of the corresponding Gram
weight and by the absolute bound for the moment monomial. Sum over
all entries, including the doubling of off-diagonal entries.

The low corner alone uses the [stronger lower bound](../boundary/TAIL.md)
$v>1/16$. The hypotheses of that bound are checked before using it.
[rectangles.py](rectangles.py) starts with a rational subdivision of
$[0,1/24]^2$. A failed trial results in a split into halves. Only leaves
with strictly negative residual upper bound count toward the total.
The final area is checked as an exact rational, in addition to the
coverage by recursion.

## Reproduction and domain of the result

Run [bulk.sh](bulk.sh) for the four regions low, high, middle, far.
The finite grid has $5\le k\le24$, $3\le r\le23$. Next vary $x$
for each $3\le r\le23$ and $y$ for each $5\le k\le24$.
[bands.py](bands.py) checks consecutive coverage of all integer
denominators from 24 to infinity using exact rational endpoints.
Finally cover the two-parameter corner. The [compact transcript](../spectra/chord-bulk.txt)
records a successful run. Counts and margins can change with numerical
search. Only the strict signs and complete coverage are required.

The conclusion from these four regions is a reduction. Under the
smaller chord hypotheses, a shifted pair at or above the chord, other
than the star and the clique, must lie in the region called star.
[MARKED](MARKED.md) specifies additional necessary conditions there.

## Integer version of the rectangle test

The marked rectangles use [integer.py](integer.py). After the same
Taylor enclosure, let $F=2^{56}$ and $P=2^{78}$. Round the coefficients
of every proposed factor to arbitrary multiples of $1/F$, and the
equality multipliers to multiples of $1/F^2$. Form their Gram products
over the integers, with denominator $F^2$ understood.

For each Taylor polynomial $g$ of degree less than $d$ with remainder
bound $E$ on the unit square, choose an integer for each coefficient
of $Pg$ by rounding down its ball midpoint. Write $a$ for the
resulting integer polynomial. Take an upper integer bound $b$ on
$$
 PE+\sum_{i,j}\left|P g_{ij}-a_{ij}\right|.
$$
Thus the input entry lies in $(a+[-b,b])/P$ everywhere on the square.
For every monomial column add the corresponding integer Gram weight
times $a$ to its residual polynomial. Charge $b$ times the sum of
absolute coefficients of the integer weight times the column bound.
All operations after input rounding are integer polynomial arithmetic.
The optional substitution for a negative coefficient of $v$ only uses
its polynomial part. The error for this column is charged at the
original absolute bound.

For each nonconstant moment column charge the sum of absolute
coefficients of its residual times its bound. For the constant column
charge the sum with the sign at degree zero retained. The final sum,
including input errors, must be strictly negative. Clear the divisor
$1000$ in the optional $v$ substitution before this test. The common
positive denominator $PF^2$ does not affect the sign. Half-width
costs used for choosing a subdivision have no role in accepting a leaf.
[star_rectangles.py](star_rectangles.py) verifies the whole square by
the same disjoint subdivision and area check as the four other regions.
