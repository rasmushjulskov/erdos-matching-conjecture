# How the program checks the certificates

This file describes the code in more detail than the paper "Two deletions
and the Erdős matching conjecture", whose notation it uses. The only
inputs are inclusive integer rectangles in $(m,r)$, rational numbers
and integer arrays. The verifier checks the covering, so a different
subdivision is equally suitable. A zero right endpoint means infinity.

## The separation test

A proposed counterexample supplies a list of real numbers, one for
each unknown moment. On that list the tests in the proof give positive
semidefinite matrices $M_i$. The entries are polynomials in the
unknowns, with coefficients depending on $(m,r)$. For any matrices
$C_i$ with the right number of rows one must then have
$$
                  \sum_i \operatorname{tr}(C_i^t M_i C_i)\ge0.       \tag{1}
$$
This remains true if $C_i$ depends on $m,r$. We exhibit polynomial
choices in the two reciprocals for which the expression is strictly
negative throughout each rectangle, even allowing **every nonconstant
monomial** to vary independently within its absolute bound.

We describe how the programs evaluate (1) and bound the errors.

## Computing moments

`algebra.py` stores a polynomial as a dictionary,
keyed by a sorted tuple of factors. The empty tuple means the constant
term. We call a list of positive integers a word and write
$M_w(X)=\prod_{a\in w}M_a(X)$. Juxtaposition appends letters. In the
variable names each letter takes one digit.

| Variable | Meaning |
|---|---|
| `de`, `w2`, `w3`, … | $u,W_2,W_3,\ldots$ |
| `P` or `H` with word $w$ | $\mathbb E P(X) M_w(X)$ or $\mathbb E Q(Y) M_w(Y)$ |
| `rP`, `rH` with word $w$ | Same averages with $S(X)$ inserted |
| `rH` with word $w$ and suffix $i j$ | $r\mathbb E Q(Y)M_w(Y)c_i^j S(X)$ for the deleted label $i$ and $j>0$ |
| `zp`, `zg` | $\mathbb E P S^2,\ \mathbb E(Q-P)S^2$ |
| `G`, `B` with two column names | $\mathcal G,\mathcal B$ of the two indicated columns |

The letter **H in the code denotes lower failure**. A column with
prefix P, H or R means $P(X) M_w(X)$, the deletion average of
$Q(Y) M_w(Y)$, or $T(X) M_w(X)$, respectively. Within
`averages.py` the other weights D, g, h and 1
are $Q-P,G,H,1$.

For an unweighted word on an upper row first partition its positions
by coinciding labels. A partition into $j$ parts has inclusion
probability $(r)_j/(N)_j$. Sum over distinct labels for the $j$
parts by inclusion-exclusion. A further partition of these parts into
blocks $B$ has coefficient $\prod_B(-1)^{|B|-1}(|B|-1)!$. Indeed
summing these coefficients over refinements gives the sum of signs
of permutations preserving each block, zero unless every block is a
singleton. Let $h$ be the word obtained by summing the original
letters in each final block. Apart from this integer coefficient
the answer is
$$
               \frac{m^j(r)_j}{(N)_j}\,x^{j-|h|}
                        \prod_{a\in h} W_a .
$$
Here $|h|$ counts letters. For sampling off a given row $Z$, replace
$N$ by $N-|Z|$ and $W_a$ by $W_a-x M_a(Z)$. Only products with
$j\le N-|Z|$ are used, including when $j>r$ and the numerator vanishes.

Write $H_w=\mathbb E Q M_w(Y)$ in this appendix. For the upper
failure moment with a single letter use
$$
 \mathbb E T M_j = \mu W_j/n_0 - m h_0(W_{j+1}-\theta W_j),
 \qquad
 \mathbb E \widehat Q M_j=d H_j+yW_j s .
$$
The first formula follows by testing the linear projection against
$M_j$. The second follows by conditioning on $Y$.

The function `edge` averages a weight times
$M_w(X)M_v(Y)c_i^j$, with an extra factor of $r$ if $j>0$.
For the upper weight expand $M_a(Y)=M_a(X)-c_i^a$ and use
$r\mathbb E[c_i^j\mid X]=M_j(X)$ for $j>0$. For the lower one
expand in the opposite direction and use
$r\mathbb E[c_i^j\mid Y]=W_j-x M_j(Y)$. For the unweighted
average with a factor $S$, the function `residual` uses
$$
 \mathbb E M_w S
   = \rho^{-2}\langle T-\mu+\lambda L,K M_w\rangle .
$$
In the off-row expansion above, terms with zero or one row factor
vanish by orthogonality. Every surviving term has a factor $x^2$.

For clarity we give details of `insert`, where the same cancellation
is useful. Put $D_w(Y)=Q(Y)M_w(Y)$,
$I_w=\mathbb E D_w S$, $I_{w,j}=r\mathbb E D_w c_i^j S$ for $j>0$,
and
$$
 \begin{aligned}
 L_w&=\mathbb E D_w L=d H_{w1}+(y-1/n_0)H_w,\\
 C_{w,j}&=r\mathbb E D_w c_i^j L\\
 &= W_j(H_{w1}-H_w/n_0)-x(H_{wj1}-H_{wj}/n_0)
       +W_{j+1}H_w-x H_{w(j+1)} .
 \end{aligned}
$$
Here $wj$ means append the letter $j$, and $w(j+1)$ appends the single
letter $j+1$. Expand the identity for two deletions in the paper for $D_w$ and divide by $\rho^2$ to obtain
$$
 \begin{split}
 (1-x)I_{w,j}={}&W_j I_w-x I_{wj}
     + d\mathcal G(\widehat D_w,T M_j)
     - x\mathcal B(\widehat D_w,T M_j)\\
 &+\mu d^2 (R W_j H_w/n_0-H_{wj})\\
 &+\frac{\lambda d}x
 \left[W_j L_w-x L_{wj}-(1-x)C_{w,j}
              + d v_m H_w(W_{j+1}-\theta W_j)\right].
 \end{split}
$$
Substituting the preceding two lines in brackets and using
$(d v_m-1)/x=-((2-y)d+xR)/(n_0(n_0-xy))$ cancels the last division
by $x$. This rule is used for $j+\sum_{a\in w}a\le3$.
For larger words the field moment may be left free.

## Which squares are used

`squares.py` lists the bases explicitly.
Only their positivity matters, so the exact order, choice of
submatrices and number of columns are immaterial.

* In `measures` the three Gram matrices P, Delta and F come from
  $P,Q-P,1-Q$. The last row and column test $S$. The last diagonal
  of F uses the bound for $\mathbb E S^2$ to increase it by a nonnegative amount. Row
  monomials with a positive power of $c_i$ are scaled by $\sqrt r$.
  Between the group with a positive power and the other group we
  multiply the entries by another factor $\sigma\sqrt r$. This is
  valid for $0\le\sigma\sqrt r\le1$ by mixing with the block
  diagonal matrix. If the two parameters of $\sigma$ are $p,q$,
  use $\sigma=p/q$ for $q>0$ and $\sigma=p/r$ otherwise. Both
  bounds are checked at the appropriate endpoint in `region`.
* `PU` uses the two-deletion weight times $U$ on $1,M_1(X),c_i+c_j$.
  The same test without $U$ is called `Pivot`. In `pivot` expand
  $(c_i+c_j)^b$, summing over $j\in Y$. The sum of zeroth powers
  is $r-1$. In `swaps`, JP and JH use the second positive measure
  from shifting. Expand each factor on the intersection as
  $M_a(Z)-c_i^a$ and sum the two label powers separately, inside
  and outside $Z$.
* In `spectrum` the matrices bp and bn use the upper and lower bound of
  $\mathcal B$ by $\operatorname{Cov}-\mathcal G$. For an upper bound on
  the covariance matrix use the columns before averaging over the
  deletion and over a common Bernoulli lower threshold. Conditional
  averaging can only reduce the second moment of any linear
  combination. For the threshold bit $Q'$ we have $P Q'=P$,
  $(Q')^2=Q'$ and $(AP+BQ')^2=P+B^2(Q'-P)$. This gives `inner`.
  In bg include the centred $M_j$ in the Gram matrix of linear
  projections. A column equal to $T$ in $\mathcal G,\mathcal B$
  uses $-\lambda L,S$ respectively.
* `offrow` uses the lemma on a disjoint row averaged with weights $H,G$. The last test uses
  $\mathcal G(T,\widehat Q)-B\mathcal G(\widehat Q,\widehat Q)
       = A\mathcal G(P,\widehat Q)\ge0$ by the common order of
  the point coefficients.
* `local` takes scalar squares, restrictions of Gram matrices, and
  copies with columns multiplied by scalars. The multipliers on
  whole matrices are nonnegative by the stated intervals, the lemma on a disjoint row,
  the two conditions of the case on $V$ and $2W_3-W_5$, the bound
  $v_1\le\bar v$, or the lower bound for $v_1$. The W matrices use moments over
  the labels, including the weight $(\max c-c_i)(c_i-\min c)$
  with the stated interval endpoints in place of the extrema.
  The scalar $W_4$ lies between zero and $(\max|c|)^2 W_2$.
* At $m=2$, `three_rows` uses the bound for $\langle G,K\widehat H\rangle$
  and the five pattern tests. For this bound the off-diagonal entry is
  $\mathbb E[P(KG-K\widehat H)]/2$, and the bottom diagonal is
  $\mathbb E P(A-\rho U)^2-\langle G,K\widehat H\rangle$.
  The three-bit expansion uses ordinary word averages, averages
  off one row and disjoint products of two columns.

## Absolute bounds for monomials

`radii.py` uses $K=1$ or $1.31$ as the cap on
$|c_i|$, and $V=7/4$ as a bound for $W_2$. Thus
$|W_j|\le VK^{j-2}$ for $j\ge2$.

On either row, bound absolute moments of $M_1$ of **even** order,
and moments of the nonnegative $M_2$ of any order, by sampling with
replacement. To see the comparison for a row of size $l$, take $l$
independent draws, then complete their support uniformly to an
$l$-set. Conditional on the set, each of its labels has expected
multiplicity one by symmetry. Apply Jensen's inequality.

Expanding the independent sum to power $n$, partition the positions by
the draw used. The falling factorial counting distinct draws is at
most $l^j$ for $j$ parts. In the first sum each singleton costs at
most one, since $l\mathbb E c_i=lm/N\le1$. A part of size $a\ge2$
costs at most $VK^{a-2}$. In the second sum any part of size $a$
costs at most $VK^{2a-2}$. Sum over partitions by choosing the part
containing the first position. For odd absolute moments of $M_1$
use Cauchy–Schwarz on the adjacent even moments.

Use $|M_j|\le K^{j-2}M_2$ for $j\ge2$ and
$|M_1|^a M_2^{n-a}\le(a|M_1|^n+(n-a)M_2^n)/n$ for $n>0$.
This bounds the first and second absolute moments of words. Write $B_w$
for the resulting bound on $\|M_w\|_2$, rounded up. The spectral
products cost at most the products of these bounds, since $r_2\le1$. We have $\|S\|_2\le1/2$ by the same norm bound and
$\operatorname{Var}T\le1/4$. Thus `zp` and `zg` cost at most
$1/4$, and a word with the residual inserted costs at most $B_w/2$.

It remains to bound $I_{w,j}$ uniformly even as $r$ tends to infinity.
The degree-$l$ multiplier of $S$ relative to $T$ has magnitude at
most $\rho^{l-2}$ for $l\ge2$. Hence
$\sum l\|S_l\|_2^2\le2\operatorname{Var}T$ as $\rho\le3/5$.
For conditioning $S$ on $Y$, the fraction of variance lost in that
degree is
$$
 1-\frac{(r-l)(N-r-l+1)}{r(N-r+1)}
   =\frac{l(N-l+1)}{r(N-r+1)}\le \frac{2l}r
$$
by the nested multipliers. Thus $r\mathbb E(S-\mathbb E[S\mid Y])^2
\le1$. Since $r\mathbb E[c_i^{2j}\mid Y]\le VK^{2j-2}$, the
contribution from this difference costs at most $\sqrt V K^{j-1}B_w$.
For the conditional mean part use
$r\mathbb E[c_i\mid Y]=1-x M_1(Y)$ at $j=1$, and
$r\mathbb E[|c_i|^j\mid Y]\le VK^{j-2}$ for $j\ge2$.
Together they prove the bound used in the checker,
$$
            |I_{w,j}|\le K^{j-1}(3B_w+1_{j=1}B_{w1}).
$$
Finally the bound for a monomial is the product of the bounds for
its factors.

## Enclosing the parameters

`box.py` writes each varying reciprocal as its
midpoint plus its half-width times a variable in $[-1,1]$. A fixed
reciprocal is just a constant. We need five functions of these
variables, $x,y,E,F,(B-b)/x$. If one dimension is fixed, use a
finite product. At fixed $m$ use
$$
 E=\prod_{i=0}^{m-1}\frac{m-iy}{m+1-(i+1)y}
$$
and replace $m$ by $m-1$ for $F$. At fixed $r$ use
$$
 E=\prod_{i=1}^{r-1}\frac{R+ixy}{1+ixy},\qquad
 F/E=\prod_{i=1}^{r-1}
 \left(1+\frac{x^2 i y^2}{(R+ixy)(1-x+ixy)}\right).
$$
Accumulate $(F/E-1)/x$ directly to avoid division by a reciprocal
which might tend to zero. In either case
$(B-b)/x=R((F-E)/x)/((1-yF)(1-yE))$.

When both coordinates vary use $u=x/(1-x)$ in this paragraph only.
Let $g_j=y\sum_{i=0}^{r-1}(iy)^j$, with $g_0=1$.
Telescoping the differences of $(iy)^{j+1}$ gives the recurrence
$$
     (j+1)g_j=1-\sum_{h<j}\binom{j+1}h y^{j-h}g_h .
$$
Define $a_j=(-1)^{j+1}g_j(R^{-j}-1)/(jy)$ for $j\ge1$.
The factor $(R^{-j}-1)/y$ starts at $1/R$ and updates by
$s\mapsto(1+s)/R$. Since $0\le g_j\le R^j$, $|a_j|\le1$.
Expand the logarithm in the second product for $E$ above. The
constant in $x$ is $(r-1)\log R$. Replacing $x$ by $u$ gives
$\log F$. Consequently
$$
 \begin{aligned}
 L&=1+\log E=\sum_{j\ge1}\left(\frac{y^j}{j(j+1)}+a_j x^j\right),\\
 D&=\frac{\log F-\log E}x
       =\sum_{j\ge1}a_j u^j\sum_{h=0}^{j-1}(1-x)^h .
 \end{aligned}
$$
After $J$ terms the respective errors are at most
$x^{J+1}/(1-x)+y^{J+1}/(1-y)$ and
$(J+1)u^{J+1}/(1-u)^2$ at the upper endpoints. The check requires
$x<1/2$. Only the integer ranks in the rectangle need to satisfy
these enclosures. Put $\phi_i(z)=\sum_{j\ge0}z^j/(j+i)!$.
Then $E=\phi_0(-1)\phi_0(L)$ and $(F-E)/x=E D\phi_1(xD)$.
For $|z|<2$ and at least 20 terms the error is bounded by twice
the absolute bound on the first omitted term.

## Integer arithmetic and checking the sign

An enclosure is an integer polynomial $p$ and a nonnegative integer
$e$ representing a function within $e/S_0$ of $p/S_0$, where
$S_0=2^{92}$. Write $|p|_1$ for the sum of absolute coefficients.
Addition is exact on polynomials. For multiplication charge the
errors $e_p(|q|_1+e_q)+|p|_1 e_q$ before rescaling, plus the
absolute sum of the discarded coefficients. Charge at most one unit
per retained coefficient for rounding. A proposed reciprocal $z/S_0$
is checked by multiplication. With $p_0$ the constant term check
$h=2|p_0|-|p|_1-e_p>0$, then use the ceiling of
$$
       \frac{|pz-S_0^2|_1+e_p |z|_1}{h}
$$
as its error in integer units. These rules apply to the entire
rectangle. For products the two variables are packed into a single
integer polynomial by sending bidegree $(i,j)$ to $i+D j$ with
$D$ strictly larger than the largest first degree in each product.

`exact.py` takes the integer coefficients of the
columns in (1) in the Chebyshev basis. Each block is stored as a flat
array with the axes first degree, second degree, row, column, in
that order with column varying fastest. Convert to powers and multiply
the columns out exactly. Double the off-diagonal entries before
pairing with the upper triangles in column order. For each monomial $v$ in the
unknowns, accumulate a polynomial $p_v$ by the rule for (1).
For the error $e_v$ sum the individual errors multiplied by the
absolute coefficient sums of their integer multipliers.

Finally convert all $p_v$ back to Chebyshev coefficients $c_{vij}$.
For the reverse transform use
$z^l=2^{-l}\sum_{a=0}^l\binom la T_{|l-2a|}(z)$, multiplying
through by the common power of two in both coordinates. Write
$B_v$ for the absolute bound on $v$, and $v=1$ for the empty
monomial. Since $|T_i|\le1$ on $[-1,1]$ the strict test is
$$
 c_{1,0,0}+\sum_{(v,i,j)\ne(1,0,0)} B_v|c_{vij}|
                       +\sum_v B_v e_v<0 .
$$
The errors receive the same common scale factor as the coefficients.
The reported margin divides the negative of this upper bound by
the absolute leading constant in the same units. Only the sign is
used. The integer comparisons precede every conversion to floating
point for display.

`verify.py` sweeps the starts and the successors of
finite ends in $m$. At each event the active $r$ intervals must
partition $[3,\infty)$ without gaps or overlaps. This is checked
separately for the three cases. A directory can be replayed without
the discovery code or its numerical packages.

The first two cases meet at the fixed threshold $V=1$. The value
of $g$ may be decreased to the minimum over each rectangle separately.

## The files

`cover.txt` gives for each certificate the case, the two ranges, the two
parameters of $\sigma$, the numbers of Chebyshev coefficients, and the
Taylor degree. A fixed coordinate needs no variable. When only one
coordinate varies it is always the first polynomial variable.

Each file in `certificates/` is a zlib-compressed JSON pair, the
specification of the region and a dictionary of integer arrays. The
search that found the integers plays no role in the check.

In a complete replay the counts in cases A, 4 and F are 72, 97 and 60.
The smallest margin is .00785499, on $33\le m\le50,\ r\ge34$ in case 4.
The scalar checks use 356 rectangles.
