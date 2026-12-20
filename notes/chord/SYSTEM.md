# Finite moment system for the weighted chord

This note specifies necessary conditions at a first counterexample. A
positive certificate for one region excludes that region. The specification
alone makes no assertion about which regions have been covered.

## Variables

Use the notation of [the first projection estimate](../boundary/FIRST.md).
It suffices to treat a pair of score at least the chord, other than the
clique and the star. Trim the lower indicator to equality by removing
maximal elements of its shift order, allowing one final fractional element.
Interpret the resulting $H$ as a random indicator by thresholding with one
uniform random number, independent of all sampled labels. A hat always
denotes an average over the threshold and a uniformly deleted label.

Set $m=k-1$, $N=kr-1$, $x=1/m$, $y=1/r$. We have
$$
 b=b(k,r),\quad B=b(m,r),\qquad a=1-b,\quad A=1-B,\quad
 \rho=\frac{x}{1-xy},\quad n=\frac{xN}{r},\quad f=\frac{N-1}{N-r}.
$$
Choose a uniform $r$-set $X$ on the ordinary labels and delete a uniform
label $i$ to obtain $Y$. Write $G=G(X)$, $H=H(Y)$, with means $g,h$.
Insertion gives $H\le G$. Define
$$
 e=g-h,\quad g=a+be,\quad h=a(1-e),\quad T=AG+B\widehat H,\quad
 \mu=\mathbb E T=A+(B-b)(1-e).
$$
Use $\mathcal T=AG+BH$ on the joint probability space. Its conditional
mean at $X$ is $T$. For $K$ the uniform disjoint averaging on upper rows put
$$
 U=\frac{A-KT}{\rho b},\qquad u=\mathbb E U=-\frac{B-b}{\rho b}(1-e),
 \qquad J=\frac{h-K\widehat H}{\rho}.
$$
Both $U,J$ depend only on $X$. Write
$$
 c_i=f(\mathbb E[T\mid i\in X]-\mu)/b,\quad
 P_d(X)=\sum_{i\in X}c_i^d,\quad L=P_1,\quad
 s=\frac{r(N-r)}{N(N-1)},\quad S_d=s\sum_i c_i^d,\quad v=S_2.
$$
Thus $S_1=0$ and $bL$ is the centred linear projection of $T$, with
$\mathbb E L^2=v$. For a tuple $p$ use $P_p=\prod_{d\in p}P_d$,
also on lower sets. Code uses $s_0=s/x$.

By [FIRST](../boundary/FIRST.md), [CLIQUE](../selector/CLIQUE.md)
and their hypotheses we may impose
$$
 e\ge e_*=yE,\quad E=\frac{b}{1-y+by},\qquad
 h>.264,\quad e<.61,\qquad
 v>.001,\quad b^2v\ge .0075x+.11e.
$$
Also $v\le1/(4b^2)\le9/4$, and
$v\le(1-e)(ab+(B-b)^2)/b^2$ by the variance bound in CLIQUE.
For the star put $D=(1-y)E$ and
$$
 c_*=f(D+B e_*-ByEn)/b,\qquad
 \tau=\frac{y}{(1+x)(1-y)},\qquad v_*=(s/x)c_*^2(1+\tau).
$$
Indeed, the singleton probability on the upper layer is $E$.
Given a specific marked label, the chance of no other mark is $En$.
The two coefficients are $c_*,-\tau c_*$. The domain is covered by
the following closed regions, as implemented in [model.py](model.py).

| Region | $e$ | $v$ |
| --- | --- | --- |
| low | $[e_*,e_*+.1]$ | $[.001,.85v_*]$ |
| high | $[e_*,e_*+.1]$ | $[1.1v_*,9/4]$ |
| middle | $[e_*+.1,e_*+.3]$ | $[.001,9/4]$ |
| far | $[e_*+.3,.61]$ | $[.001,9/4]$ |
| star | $[e_*,e_*+.1]$ | $[.85v_*,1.1v_*]$ |

## Identities and signs

A matrix condition below holds for the actual moments. Products of
several expectations are ordinary scalar products of numbers. The search
later replaces distinct monomials by independent variables.

**State matrices.** The state names in the code have the following meanings.

| Code | Weight | Set used for local powers |
| --- | --- | --- |
| p, o | $1$ | $X,Y$ respectively |
| g, t | $G,\mathcal T$ | $X$ |
| w, v, d | $H,G-H,1-G$ | $X$ |
| h | $H$ | $Y$ |

The routines `raw`, `field`, `square` take expectations under these
weights of $P_p$, of $P_p$ times $U$ or $J$, and of pairs of fields.
In particular the letter v as a state is distinct from the scalar $v$.
The state matrices are Gram matrices of local powers through degree four,
$U,J$, or subsets of these enlarged by global factors. Subtracting the
matrix for h from that for o gives weight $1-H$.

The conditional smaller chord gives $U\ge0$ on $G=1$. The smaller rank
bound gives $K\widehat H\le 1-B/(1-y+By)$ there. On $H=1$ the second
restriction in CLIQUE gives
$$
 \mathbb E[U\mid Y]\ge
 \frac{x}{\rho b}(A-h+\rho\mathbb E[J\mid Y]).
$$
Use the difference of the two sides as a nonnegative weight on lower
features. This restriction is conditional on $Y$, so the tested features
only depend on $Y$ and global scalars. Finally $\rho b U\le A$,
giving the residual cap by multiplication by $HU$ or $(G-H)U$.

**Point weights.** Write $C=f(1-\mu)/b$ and
$J_0=f(\mu-(A+By)hn)/b$. The proof of FIRST gives $-J_0\le c_i\le C$.
The sharper bound
$$
 c_i\le C'=C-fBy(1-h)n/b
$$
follows by conditioning the deletion on whether it removes $i$.
Write $h_i,h_{\neg i}$ for the conditional lower densities with and
without the label. With $\pi=(r-1)/N$, the exact identity
$h=\pi h_i+(1-\pi)h_{\neg i}$ gives
$$
 1-((1-y)h_i+y h_{\neg i})
 =yn(1-h)+(1-yn)(1-h_i)\ge yn(1-h).
$$
For $C'$ use the maximum of $C$ at the upper endpoint of the $e$
interval and subtract the minimum penalty at the lower endpoint.
The bound $J_0$ is increasing since $(A+By)an>B-b$.
We use these endpoints for the
power matrices of the measure $s\sum_i\delta_{c_i}$, sometimes multiplied
by $c_i^2$ or by $(C-c_i)(J_0+c_i)$. The power covariance matrix is the
Schur complement at $S_2$ in the Gram of $c_i,c_i^2,c_i^3$, multiplied
by $S_2$. Range matrices use the two endpoint differences and their product
as nonnegative weights. The scalar matrices are outer products.

**Harmonics.** Extend the operator
$\mathcal D=(\mathbb E-K)/\rho$ to the joint space by first averaging
given $X$. It is the identity on the centred linear functions of $X$.
On the centred orthogonal complement its eigenvalues lie in $[-c,cd]$
where
$$
 c=\frac{x(1-y)}{1-2xy},\qquad d=\frac{x(1-2y)}{1-3xy}
$$
by the [finite disjoint spectrum](../slice-exchange/THREE.md).
This includes the additional zero eigenvalues. For features with covariance
matrix $M$, first-projection Gram $L_1$, and bilinear forms $D_j$ for
$\mathcal D^j$, put $R=M-L_1$, $W=D_1-L_1$, $Z=D_2-L_1$.
Then all of
$$
 cR+W,\quad cdR-W,\quad c^2d R+(cd-c)W-Z,\quad
 \begin{pmatrix} R&W\\ W&Z\end{pmatrix}
$$
are positive semidefinite by testing on each eigenvalue. The same remains
true if $M$ is increased in positive semidefinite order.

In `base` the features are $G,\widehat H$ and only the variance
of $\widehat H$ is enlarged, to $(1-y)(1-xy)h(1-h)$ by the centred
deletion norm. The off-diagonal entry of the first Gram is nonnegative
by common ordering of point coefficients. In `joint` the features are
local power sums, $\mathcal T$ times upper polynomials and $H$ times
lower polynomials. Compute products using $\mathcal T^2=H+A^2(G-H)$
and $\mathcal T H=H$. Each $P_j(X)$ is a constant plus a linear
function. Thus
$$
 \mathbb E[T P_j]=\mu f S_j+bS_{j+1},\qquad
 \mathcal D\mathcal T=b(U-u),\quad \mathcal D H=J.
$$
Unknown first or disjoint correlations are shared variables. In the first
Gram one may omit the duplicate column for $\mathcal T$, since its first
projection is $bP_1$. Only the last nine rows are needed for testing
the other harmonics.

**Sampling.** [sampling.py](sampling.py) uses the finite inclusion
probability $(a)_j/(N)_j$ for $j$ distinct labels in a row of size $a$,
with falling factorials. Start by partitioning the factors according to
equal sampled labels. Distinct indices are then expanded into ordinary
power sums by partition inversion. Equivalently, for a final block of
size $u$ count refinements into $j$ parts by the Stirling number
$\left\{ {u\atop j}\right\}$ and multiply by $(-1)^{j-1}(j-1)!$.
Combine those factors over blocks and use the inclusion probability
at the sum of their $j$'s. This is `weights`. For a disjoint sample use
the complement sums $S_d/s-P_d(X)$ and population $N-r$. Pairing with
a centred variable removes all terms without local factors, so division
by $\rho$ is regular even as $x$ tends to zero. Inserting a point into
$Y$ uses $P_d(X)=P_d(Y)+c_i^d$ with $i$ uniform off $Y$. Deletion
uses the reverse identity with $i$ uniform in $X$.

**Boundary.** The matrix tests generalize [the boundary measure](../boundary/MEASURE.md).
On an upper row, average over the deleted point $i$ and sum over a
second point $j$ of the row. For any symmetric polynomial $q(c_i,c_j)$
nonnegative on the allowed interval, the expression
$$
 \mathbb E_{i\in X}\sum_{j\in X} H(X-i)(c_j-c_i) q(c_i,c_j)
$$
is nonnegative by pairing $(i,j)$ and $(j,i)$. It is supported on $G$
and may also be multiplied by $U$. The boundary matrices use squares
of polynomials in $P_p(X)$ and $c_i+c_j$. Extra factors are
$(c_i-c_j)^2$, $(C'-c_i)(C'-c_j)$, $(J_0+c_i)(J_0+c_j)$ and the sum
of the two mixed products, using fixed upper bounds for $C',J_0$.

For verification of `insert_field`, put
$F(p)=\mathbb E[H P_p(Y)U(X)]$, $M(p)=\mathbb E[H P_p(Y)]$ and
$D(p,l)=\langle H P_p(Y),\mathcal D((A-\mathcal T)P_l(X))\rangle/b$.
Then for $l>0$,
$$
 r\mathbb E[H P_p(Y) U(X)c_i^l]=
 \frac{x}{1-x}\left(
 \frac{S_l}{s}F(p)-F(p\cup\{l\})-u f S_l M(p)
 +\frac{S_{l+1}}{\rho}M(p)+D(p,l)\right).
$$
Indeed, expose $Y$ and a disjoint upper row $Z$ first. The deleted point
is uniform on the $(m-1)r$ unused labels. Use
$S_l/s-P_l(Y)-P_l(Z)$ for their power sum and expand the last term
by disjoint averaging. This proves the formula. Expanding
$P_p(X)=\prod_{j\in p}(P_j(Y)+c_i^j)$ now gives all the insertion
identities and all entries of the boundary matrices.
