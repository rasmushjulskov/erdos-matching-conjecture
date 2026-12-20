# A sharp two-layer inequality for three rows on a finite set

This is a computer-assisted proof with an exact arithmetic certificate. It
does not require a conjecture at any smaller rank. A separate derivation of
the exchange test is in [EXCHANGE.md](EXCHANGE.md). The accompanying Python
code is part of the proof. It has not been formalized in Lean.

## Statement

Let $r\ge2$, $t=r-1$, $N=3r-1$. Write $G,H$ both for two shifted families
on $[N]$ of ranks $r,t$ and for their indicators. Suppose that every
one-point extension of every member of $H$ belongs to $G$, and that no
two members of $G$ together with a member of $H$ partition $[N]$. Write
$g,h$ for their uniform densities. Then
$$
 g+\frac{4r-2}{5r-2}h\le 1.                                      \tag{1}
$$
Equality holds exactly for the full upper layer with empty lower layer,
and for the two layers meeting $\{1,2\}$.

This is the three-row case of the stronger intermediate inequality in
[J. López's project on five-sets](https://github.com/Javilop/erdos-1020-five-sets).
The product-space energy argument of [Zhi Ling](https://arxiv.org/abs/2612.27190)
motivated using pair indicators and testing a derivative. Here everything
is on one finite permutation space. The three-row matching conjecture
itself was already known. The all-$k$ chord would imply the full matching
conjecture by the existing tower reduction.

For $r=2$, at most two vertices are in $H$. Three would give a partition
by extending two of them with the other two vertices. If $H$ is a
singleton, the edges off it are intersecting, hence at most three by
complementation on four vertices. Thus $|G|\le7$. With two vertices in
$H$, the seven incident edges are forced and any further edge makes a
partition. These counts give the claim. Assume $r\ge3$ from now on.

## 1. A finite list of moments

Permute the labels uniformly into three ordered rows of $t$ slots and
two individual spare slots. In the program a flag `hi` is membership
of row $i$ in $H$ and `gij` is membership of row $i$ with spare $j$ in
$G$. Rows and spares are numbered starting at zero. In each row record
the number of successful spares, or record 3 for membership in $H$.
By shifting, a row scored 1 accepts the smaller spare. By insertion, a
row scored 3 accepts both. If the sorted scores are $i\le j\le l$, the
partition condition excludes $l=3,i\ge1,j\ge2$. The remaining fifteen
types are the list `STATES` in [slice3.py](slice3.py). Conditional on a
type, all permutations of its rows and both orders of the spares are
equally likely by slot symmetry. Let $p$ be the vector of type probabilities.

Use letters $a,b,c\in\{g,h\}$ to index the two ranks. For a fixed slot
set $A$ of the indicated size let $f_a(A)$ be its membership indicator
after placing the labels. For disjoint $A,B$ let $q_{ab}=f_a(A)f_b(B)$.
The program places $A$ on row 0 with spare 0 if upper, and $B$ on row 1
with spare 1 if upper. Write $K_{ab}f_b$ for the average over the second
set given the first, and
$$
 W_{ab}=f_a K_{ab}f_b.
$$
The mean of any flag product used here is an explicit linear function of
$p$, obtained by the twelve placements in `law`. We use the following
quadratic expressions, whose weights appear in [cert3.py](cert3.py).

* `F` records the two single-row second moments and their nested cross
  moment. `K` records the three disjoint moments. `same` records two
  upper flags sharing the base row and `spare` two sharing only a spare.
* `ab.test` records the inner product of $q_{ab}$ with the indicated
  single flag. Only the tests retained by the certificate are needed.
  In all these moment expressions subtract the raw mean from the sum of
  its orthogonal components, obtaining zero.
* `Wabc` is the identity
  $\langle W_{ab},K_{ac}f_c-W_{ac}\rangle=0$, since the two factors
  have disjoint support.
* `Qab` is the sum of the squared norms of the retained orthogonal
  projections of $q_{ab}$, including the constant, minus its mean.
  This is nonpositive by Bessel's inequality and $q_{ab}^2=q_{ab}$.
* `Iab` and `Nab` are the nonpositive exchange expressions below.

In particular, all these expressions together with their indicated signs
are valid for actual Boolean families. Take their weighted sum $S$. The
eleven weights of `Q`, `I`, `N` are positive, so $S\le0$.

## 2. Exchange inequalities

Write $D\phi(A)=\sum_{i\in A,j\notin A}(\phi(A)-\phi(A-i+j))$.
Let $D_{A:C}$ restrict the targets to the remaining slots $C$ outside
$A\cup B$. Put
$$
 T_{ab}(\phi)=\frac{N-|A|}{|C|}\mathbb E[q_{ab}D_{A:C}\phi(A)].
$$
For any shifted real test $\phi$ on the first slice,
$$
 T_{gh}(\phi)\le\tfrac12\langle G,D\phi\rangle,\qquad
 T_{hg}(\phi)+T_{hh}(\phi)\le\langle H,D\phi\rangle.             \tag{2}
$$
Indeed, condition on $A$ and on exclusion of the target from $B$.
The prefactor cancels its exclusion probability. Average the two
orientations of each swap. The factor involving the first flag becomes
half the product of its difference and that of the test, hence is
nonnegative. The other factor is the mean on the complement of the
union of the adjacent sets. When the difference is nonzero one endpoint
is selected. For an upper endpoint the remaining $2t$ labels cannot
have complementary members of $H$, as one could be extended with the
deleted point. For a lower endpoint the remaining $2r-1$ labels cannot
have a complementary upper and lower member, for the same reason.
This gives (2) exactly.

For a shifted $u$, solve $D\phi=u-\mathbb E u$ with mean zero.
The connected slice graph gives existence and uniqueness. For two
labels $i<j$, subtract the equations at $R+i,R+j$. The resulting
operator on the difference function is $D'+N I$, where $D'$ is the
smaller slice Laplacian off $i,j$. A negative minimum is impossible,
so $\phi$ is shifted. Use for $u$ the nested conditional average of $f_b$
on the first slice (`Iab`), or $-K_{ab}f_b$ (`Nab`). Both are shifted
by coupling with a transposition. In each case use left minus right in
(2). The constant contribution is zero.

## 3. Orthogonality on slots and labels

A real array on $d$-subsets is harmonic if its sum over the extensions
of each $(d-1)$-set is zero. Use the counting inner product on label
arrays and the uniform mean inner product on slot arrays. For each
degree choose a counting-orthonormal basis $v$ on the label side. If
$u$ is harmonic on slots, the corresponding function on bijections is
$$
 \sqrt{\frac{D_d}{\binom Nd}}\sum_{|J|=d}u(J)v(\pi J),
 \qquad D_d=\binom Nd-\binom N{d-1}.
$$
For fixed $v$ this is an isometry, and the images for different $v$ or
degrees are orthogonal. For completeness, the kernel
$\mathbb E[v(\pi J)v'(\pi J')]$ depends only on $|J\cap J'|$.
Expanding in $\binom{|J\cap J'|}i$, every term below either degree
annihilates a harmonic array by summing over supersets. At equal degrees
only the identity term survives on harmonics. The kernel vanishes on the
orthogonal complement of harmonics and has trace $\langle v,v'\rangle$,
which gives the normalization above. The dimension $D_d$ follows because
the transpose of deletion is injective at degree $d-1<N/2$. Indeed for the
unnormalized inclusion operator $U_j$ from degree $j$ to $j+1$,
$U_j^* U_j-U_{j-1} U_{j-1}^*=(N-2j)I$ by counting common extensions.

For a group of $a$ slots, the invariant harmonic with value one on
$d$-sets inside it is
$$
 \psi_a(J)=(-1)^{d-i}\frac{(a-i)_{d-i}}{(N-a)_{d-i}},
 \qquad i=|J\cap A|,
 \qquad P_a=\|\psi_a\|^2=\frac{(a)_d(N-d+1)_d}{(N)_d(N-a)_d}.       \tag{3}
$$
Parenthesized subscripts denote falling factorials. The recurrence follows
by deletion. Squaring and summing by intersection size gives the norm,
using
$\sum_{j=0}^d\binom dj (a-d+j)_j/(N-a)_j=(N-d+1)_d/(N-a)_d$
by Vandermonde's identity after clearing the denominator. There is no
such component if $a<d$. Averaging a harmonic $u$ under permutations
preserving $A$ yields $u(A^d)\psi_a$, where $u(A^d)$ means its average
on $d$ slots in $A$. In particular
$\langle u,\psi_a\rangle=P_a u(A^d)$.

These components span every single flag, since the dimensions through
degree $a$ sum to $\binom Na$. They diagonalize $D$ with eigenvalue
$d(N-d+1)$, by substituting (3) at $J\subseteq A$ and using invariance.
For each fixed label basis vector write the single-flag arrays as
$z_g\psi_r,z_h\psi_t$. For the pair flags use arbitrary harmonic arrays
$u_{gg},u_{gh},u_{hh}$ invariant under permutations within $A,B,C$,
symmetric in $A,B$ for equal ranks. This invariance follows by projecting
a function invariant under those permutations. Labelled row averages
$W_{ab}$ have coefficient $u_{ab}(A^d)$. All occurrences of a given
flag or pair are transported by slot permutations, so these variables
are shared. Only the pair norm inequality can involve unused components
of the permutation space.

## 4. The matrices in ordinary coordinates

For $d<r$ take as independent entries of a pair array the boundary
$u_{ij}=u(A^i B^j C^{d-i-j})$ for $i+j=d$, identifying symmetric entries
when appropriate. Determine the others from
$$
 (|C|-d+i+j+1)u_{ij}
 =-(|A|-i)u_{i+1,j}-(|B|-j)u_{i,j+1}.
$$
Use the actual multinomial weights
$\binom{|A|}i\binom{|B|}j\binom{|C|}{d-i-j}/\binom Nd$
for the squared norm. Disjoint conditioning of $f_b$ onto $A$ has
coefficient $K_b z_b$ where $K_b=(-1)^d(b)_d/(N-b)_d$. A nested inner
product uses the smaller $P$. For a test flag on $F$, its pairing with
the pair array is $z_f P_f u(F^d)$. If an upper test consists of a base
and a spare, a random $d$-subset of it uses the spare with probability
$d/r$. This gives the two terms in `slice3.degree`. The two upper
moments sharing a base or one spare use, respectively,
$$
 1-\frac{d(N-d+1)}{r(N-r)},\qquad
 (1-d/r)K_r+(d/r)(-1)^{d-1}\frac{(r-1)_{d-1}}{(N-r)_{d-1}}
$$
times the upper squared norm.

In (2) averaging the restricted swaps in the test direction gives the
coefficient
$$
 D_{ab}=\frac{N-a}{N-d+1}\left[u(A^d)-u(A^{d-1}C)\right].          \tag{4}
$$
Indeed the replacement is visible on a random $d$-subset of $A$ with
probability $d/a$, and the inverse Laplacian divides by $d(N-d+1)$.
Define $b_g=z_g/2-D_{gh}$ and $b_h=z_h-D_{hg}-D_{hh}$.
The `Iab` and `Nab` contributions are
$-P_{\min(a,b)}z_b b_a$ and $P_a K_b z_b b_a$.
Here and in the formulas with $P$ the arguments denote the ranks.
These rules give the complete quadratic forms in [slice3.py](slice3.py).
Only degrees 1 and 2 require those full matrices in the proof.

## 5. The six-dimensional calculation for all higher degrees

The following details justify [tail3.py](tail3.py). Put
$$
 x=1/r,\quad y=d/r,\quad z=1/d,\quad
 \rho=(-1)^d(r)_d/(2r-1)_d,\quad
 \delta=(1-y)(1-y/2),\quad s=\sqrt\delta.
$$
For a group $A$ write $p_A=\sqrt{P_a/P_r}$, so $p_g=1,p_h=s$.
Use normalized variables $Z_a=\sqrt{P_a}z_a$ and
$V_{ab}=\sqrt{P_a}u_{ab}(A^d)$. The six retained coordinates are
$(Z_g,Z_h,V_{gg},V_{gh},V_{hg},V_{hh})$.

On the pair harmonic space, use Riesz vectors $e_A=\psi_a/\sqrt{P_a}$
and $m_A$ defined by
$$
 \langle m_A,u\rangle=\sqrt{P_r}\frac{N-a}{N-d+1}
 \left[u(A^{d-1}C)+\frac{a-d+1}{N-a}u(A^d)\right].
$$
The direction of (4) after normalization is $e_A-p_A m_A$. Use the
analogous vectors at $B$. For the three pairs $gg,gh,hh$ the complementary
test direction is respectively $e_C,e_C,e_C/p_C$.
Project to the symmetric subspace for equal ranks by averaging the
$A,B$ directions. A lower test in an upper group contributes $s e_A$.
An upper test adjoining a spare from $C$ to a lower group contributes
$s e_A+(1-\delta)m_A$, since $d(N-d+1)/(r(N-t))=1-\delta$.
For $gg$ an upper test on $C$ with a spare in $A$ contributes $s e_C$
after symmetry. These are all the directions needed by the certificate.

For clarity, the Gram matrix follows from the following scalar products,
with group sizes denoted by $a,b,c$.
$$
\begin{aligned}
 \langle e_A,e_B\rangle&=p_Ap_B\rho,&
 \langle m_A,e_A\rangle&=0,\\
 \langle m_A,e_B\rangle&=p_B\rho,&
 \langle m_A,e_C\rangle&=-\tfrac bc p_C\rho,\\
 \|m_A\|^2&=\frac{b(a-d+1)(N-a-d)}
 {c\,d(N-d+1)(N-a-1)p_A^2},&
 \langle m_A,m_B\rangle&=\rho\left(1-\frac{(N-a)(N-b)}{dc(N-d+1)}\right).
\end{aligned}                                                        \tag{5}
$$
The first four follow by evaluating (3). For the marked direction take
weights $w=1$ on $C$ and $-c/b$ on $B$. The array
$v(J)=b_j\sum_{i\in J\setminus A} w_i$, $j=|J\setminus A|$, is harmonic
for $b_1=1$ and
$b_{j+1}=-(a-d+1+j)b_j/(N-a-j-1)$, with the value zero for $j=0$.
This array spans the marked direction. To see the proportionality,
symmetrize a test array within the three groups. For each fixed $j$
the difference of its means with a marked outside point in $C$ and in $B$
satisfies the displayed recurrence for $b_j$ after conditioning on that
point and deleting one further slot. Equivalently, on the full harmonic
space the representing vector is the harmonic projection of the array
supported on $j=1$ with these outside weights. Projection commutes with
permutations of the outside labels, so it remains linear in their sum on
$J$ and deletion gives the same recurrence. Its norm calculation uses
$$
 \|v\|^2=\frac{c(N-a)}{b\binom Nd}
 \sum_{j=1}^d \binom a{d-j}\binom{N-a-2}{j-1}b_j^2.
$$
The sum is (3) at $(N-2,a,d-1)$ multiplied by $\binom{N-2}{d-1}$.
Evaluating the marked functional on $v$ gives the squared norm in (5).
For the last entry use
$v(B^{d-1}C)/v(B^d)=(d-1)/d-b/(dc)$ in the functional at $B$.
All statements about a group require the underlying averages to exist.
At $d=r$ the lower single flag and its $V$ coordinates are zero.
For $a=t$ the marked functional still exists with the second summand
zero. Its squared norm uses
$(a-d+1)(N-a-d)/p_A^2=2r^2$, also obtained directly from the sum for $v$.
One can omit every unavailable $e$ direction. The code pads these with
orthogonal dummy directions having zero retained value and zero test
coefficient. The cross terms with these directions vanish at $s=0$.
The same formulas apply when $C$ is lower and $d=r$.

For each pair let $U$ denote the list of retained directions (one or two)
and $E$ the other directions. Write their Gram matrix as
$\left(\begin{smallmatrix}G&B\\B^T&C\end{smallmatrix}\right)$.
Here $G$ is $(1+p_A^2\rho)/2$ for a symmetric pair, or the two by two
correlation matrix with off-diagonal $s\rho$ for a mixed pair.
It is positive definite since $|\rho|<1$. If $\sigma$ is the positive
pair norm weight and the linear coefficient in the pair array is
$U L_1 Z+E L_2 Z$, completing the square with $U^*u=V$ gives the lower bound
$$
 \sigma V^TG^{-1}V+
 V^T(L_1+G^{-1}B L_2)Z-
 \frac{Z^TL_2^T(C-B^TG^{-1}B)L_2Z}{4\sigma}.                 \tag{6}
$$
This uses only the orthogonal projection onto the span of $U$, and
requires no independence of the other directions. The three applications
of (6), the $W$ identities and the terms involving singles alone are
exactly the six by six matrix returned by `tail`. A positive definite
matrix forces all six retained variables to vanish in the equality case.
The original positive pair norms then force the pair arrays to vanish too.

## 6. The exact certificate and the conclusion

Run [replay.sh](replay.sh) from this directory. The proof uses the
certificate and the exact verifier. The numerical search scripts are
optional. The verifier performs the following checks.

1. With $x=1/r$, the free weights are the 22 affine polynomials in `HINT`.
   Solve the displayed linear system in `cert3.build` over $\mathbb Q(x)$
   for the other 19 weights. All 21 defining equations are then checked,
   including the two omitted in the square solve. Denominators and all
   eleven inequality weights have strict sign on $[0,1/3]$.
2. Suppose the score in (1) is at least 1. Among the fifteen types the
   excess vector $l$ has one positive entry at $j=033$, one zero at
   $222$ and all others negative. The nonnegative vectors with
   $l^Tp\ge0$ are generated by $e_j$ and
   $e_i-(l_i/l_j)e_j$ for $i\ne j$. The coefficient of $e_j$ is
   $l^Tp/l_j$. On these generators the constant quadratic form of $S$
   has 114 strictly positive entries in its upper triangle. The six
   zeros are precisely the pairs among $003,113,222$. The constant
   form is thus nonnegative, strictly positive if (1) fails.
3. At degrees one and two, the six and nine dimensional matrices
   annihilate the explicit star vectors in `slice3.degree`. They are
   the centred degree-one and degree-two parts of the event that the
   two centres hit the indicated groups, viewed as functions of the
   unordered centre pair. Indeed for any such event $f$ of mean $\mu$,
   the degree-one coefficient at slot $i$ is
   $\sum_{j\ne i}(f(ij)-\mu)/(N-2)$, leaving a harmonic residual of
   degree two. The first coordinate is nonzero in both vectors. Deleting
   this coordinate gives five and eight strictly positive $LDL^T$ pivots.
4. For $3\le d\le11$, [fixed3.py](fixed3.py) verifies the six pivots
   from (6) on $0\le x\le1/d$. The factors of $s$ are handled by
   congruence, scaling $Z_h,V_{hg},V_{hh}$ by $s$ and cancelling the
   resulting $\delta$ in just their pivots. The unscaled pivots are
   continuous and strictly positive up to the endpoint. All univariate
   signs are certified by nonnegative coefficients after the fractional
   linear change mapping the positive ray to the stated interval, with
   the endpoints checked separately.
5. For $d\ge12$, $|\rho|\le2^{-d}$ since the first three factors of
   $(r)_d/(2r-1)_d$ multiply to at most $1/8$ and each further factor
   is at most $1/2$. Thus take $y\in[0,1]$, $z\in[0,1/12]$, $x=yz$,
   $|\rho|\le1/4096$. [boxes3.py](boxes3.py) exhausts this rectangle
   by bisection. Weights are enclosed by endpoint values after a
   derivative sign test, or a certified derivative bound. All interval
   arithmetic rounds outwards on a dyadic grid using integers, including
   the square root by integer square root. If the symmetric matrix lies
   in $M\pm E$, it is bounded below by
   $M-\operatorname{diag}(E\mathbf1)$ by $2|uv|\le u^2+v^2$.
   The integer-scaled leading principal minors are positive on 3,224
   boxes covering the rectangle.

It follows that $0\ge S\ge0$, with contradiction for positive excess.
This proves (1).

## 7. Equality

At equality all nonconstant variables above degree two vanish. In each
of degrees one and two the coefficient vector is proportional to the
corresponding star vector, separately for every label basis element.
Consequently every linear identity between single flags, their nested
averages and $W$ functions holding on the star holds up to an additive
constant on each slice. To justify this transfer, these operators
act by scalars on each indicated degree or extract a pair boundary
coordinate. The star has nonzero components in both degrees.

Two such expressions, evaluated by counting the centres on the star,
are
$$
 \mathbb E_{v\notin Y} G(Y+v)-(1-1/r)H(Y),\qquad
 W_{gg}(X)-\frac{r^2}{2r-1}
       \left(G(X)-\mathbb E_{v\in X}H(X-v)\right).
$$
If $H$ is empty then $G$ is full. Otherwise $G$ is not full by the
partition condition. The first expression has constant $1/r$ by
evaluating at a member of $H$. The second has constant zero by
evaluating off $G$ and using insertion. Thus every absent lower set
has exactly two upper extensions in $G$. Every selected upper set has
at most one absent lower subset, since two would give
$W_{gg}\ge2r/(2r-1)>1$.

For an absent lower set $Y$, let $i$ be either successful extension.
Every replacement of a point of $Y$ by $i$ belongs to $H$. By shifting,
$i$ must be smaller than every point of $Y$. By shifting $G$, the two
successful labels must be $1,2$. Hence all absent lower sets avoid the
two centres. Conversely, from any such absent set (there is one since
$G$ is not full), replacing a label by any other noncentre keeps it
absent, since the intervening upper set is absent. Connectivity gives
every lower set avoiding the centres. The extension counts and insertion
now give precisely the two-centre star on both layers, as claimed.
