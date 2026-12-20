# A fixed positive distance from the star

Let $k=m+1\ge5$, $r=t+1\ge3$, $N=kr-1$, $x=1/m$ and $y=1/r$.
For any row count $s$ and rank $d\ge2$ write
$$
 D(s,d)=\frac{\binom{s(d-1)}d}{\binom{sd-1}d},\qquad
 F(s,d)=\frac{dD(s,d)}{d-1},\qquad
 b(s,d)=\frac{D(s,d)}{1+D(s,d)-F(s,d)}.
$$
Write $D,E,b$ for these numbers at $(k,r)$, and $a=1-b$.
For a shifted family without a perfect matching on $kr$ labels,
let $G,H$ be the two layers at the last label, with densities $g,h$.
Mark the first $m$ labels. On the other $P=kt$ ordinary labels let
$G_0,H_0$ denote the exterior restrictions, with densities $u_0,u_1$.

**Theorem.** Assume LS$(k,t)$, LS$(m,r)$ and LS$(m,t)$. If
$ag+bh\ge a$, either the family consists of all rows meeting the
marks or
$$
 w=(1-E)u_0+E u_1>1/25.
$$
In fact $w>1/20$ if $r\ge5$, $w>1/18$ if $k\ge25,r\ge6$,
and $w>1/16$ if $k\ge65,r\ge12$. Since $u_1\le u_0$, the same
bounds hold for $u_0$. These tests apply to a first failure of LS
in the two parameters. They do not presuppose any stability estimate
at the smaller parameters.

The mass gained off the star in the score is $bw$, by $aD=b(1-E)$.
Hence the total weighted loss on rows meeting the marks is at most
$bw$. In particular $w=0$ forces the star. We may also use these
arguments for shifted fractional $H\in[0,1]$ supported on the
original lower layer, provided the score condition holds. Average
indicator inequalities over the common threshold of $H$.

## 1. Deleting the marks and one more point

Let $\epsilon_0,\epsilon_1$ be the failure probabilities on the two
layers given exactly one mark. Comparing singleton losses to gains as
in [the first gap estimate](GAP.md) gives
$$
 \frac{1-E}{1-y}\epsilon_0+
 E\frac{1-y}{1-y+xy}\epsilon_1\le w.                          \tag{1}
$$
For an exterior ordinary label $i$, denote the two conditional
densities given its inclusion by $u_{0,i},u_{1,i}$. Put
$d=D(k,t)$ and $f=F(k,t)$. We claim
$$
 (1-f)u_{0,i}+f u_{1,i}\le Lw,\qquad
 L=(1+x)(1-f)\max\left\{\frac{(1-d)(1-y)}{d(1-E)},\frac1E\right\}.       \tag{2}
$$

Delete all $k$ labels consisting of the marks and $i$ and use them
as roles in [the reassignment lemma, §4](REASSIGN.md). A row that
accepts $i$ accepts every mark. Otherwise, if $j$ marks fail, the
averaged failure cost in layer $\ell$ is
$$
 R_\ell(j)=\binom{kt-1-t+\ell}{m-j}/\binom{kt-1}{m-j}.
$$
This has endpoints $d,1$ on layer zero and $f,1$ on layer one.
It lies below their chord since it is proportional to the falling
factorial $(kt-1-m+j)_{t-\ell}$, a convex sequence on this
domain. The weighted average cost is at least $b(k,t)$ by LS$(k,t)$.
The constant endpoint costs already average to $b(k,t)$. Thus the
reduction from rows accepting $i$ is at most the increase due to
failed marks. Dividing by $b(k,t)$ gives
$$
 (1-f)u_{0,i}+fu_{1,i}
 \le (1-f)\left(\frac{1-d}{d}\epsilon_{0,\neg i}
                                  +\epsilon_{1,\neg i}\right).
$$
Here the singleton tails are conditioned to omit $i$. This increases
the upper bounds on their means by factors at most $1+x$ and
$(1+x)(1-y)/(1-y+xy)$, respectively. Apply (1).

## 2. A comparison off an exterior row

Write $F=F(m,r)$, $B=b(m,r)$ and $A=1-B$.
Off any accepted exterior upper row $X$ the smaller problem gives
score at most $A$. Its two probabilities of avoiding the marks are
$$
 D'=(1-y-x)F,\qquad E'=(1-x)F.
$$
Indeed, the first $m-1$ marks leave $m(r-1)$ ordinary labels,
including the last mark. Set
$$
 \xi=1+\frac{y(1-F)}{1-y},\quad S=AD'+BE'=B(1-x\xi),\quad
 \nu=BE'/S,\quad \eta=\frac{1-\nu}{1-E}.
$$
Here $\nu=F(1-x)/(1-x\xi)\ge F\ge E$, so $0<\eta\le1$.
Write $\widehat H_0$ for the average over deleting one uniform point.
Use the weight $W=(1-\nu)G_0+\nu\widehat H_0$ on exterior upper rows.
Its mean $z$ satisfies $\eta w\le z\le w$, and insertion gives $W\le G_0$.

Let $K$ take a uniform disjoint exterior upper row, and $K_j$ take a
uniform disjoint exterior row of size $j$. For each layer and each
positive number of marks, let $V_i$ be the failure function on the
remaining exterior coordinates, averaged over that many marks. Let
$j_i$ be its exterior rank and $\pi_i$ its probability off $X$ including
the smaller layer weight $A$ or $B$. These probabilities are independent
of $X$. Their sum is $1-S$ and $j_i\le t$. Comparing with the star on
all $m$ marks gives on $G_0=1$
$$
 Bx\xi+S KW\le\sum_i\pi_i K_{j_i}V_i.                         \tag{3}
$$
The first term is the excess score $B-S$ of that star. For the
second term, averaging a deletion after sampling a disjoint upper
row gives a uniform disjoint lower row.

With $l=\sum_i\pi_i\mathbb E V_i$ we have
$$
 l\le bw\max\left\{\frac{A(1-D')}{a(1-D)},\frac{B(1-E')}{b(1-E)}\right\}
 \le BJw,\qquad J=1+\frac{xF}{1-E}.                           \tag{4}
$$
For the first inequality condition on hitting a mark in each layer.
The ratios of new to old probabilities increase with the number of
marks, since the ratio $\binom{P-r}{j}/\binom Pj$ decreases with
exterior rank $j$. Mean failures decrease with the number of marks,
by replacing an exterior label by a mark. Opposite ordering gives the
bound by the ratio of total masses. For the second inequality use
$b\le B$, $a\ge A$, $D-D'\le xF$, $E-E'\le xF$ and $D\le E$.

## 3. Entropy estimates

We give details of the slice estimates, adapting the degree-entropy
and disjoint-correlation bounds of [Ling](https://arxiv.org/abs/2612.27190).
For a function $0\le V\le1$ of positive mean $v$ on a uniform
$j$-subset of $P$ points let $q=j/P$, $a_i=\mathbb E[V\mid i\in X]/v$.
With $\chi(u)=u\log u-u+1$ and $0\log0=0$ we have
$$
 q\sum_i\chi(a_i)\le\log(1/v).                               \tag{5}
$$
Indeed, under density $V/v$ the expectation of the logarithm of
$\prod_{i\in X} a_i$ equals the left side. Jensen bounds it by
$\log((1/v)\mathbb E\prod_{i\in X} a_i)$, which is at most
$\log(1/v)$ by the elementary symmetric mean inequality since
$\sum_i a_i=P$. Zero coordinates are absent under this density.

For $W$ write $p=r/P$, $p'=p/(1-p)=x/\omega$, with
$\omega=1-y(1+x)$. Its link at $i$ is
$(1-\nu)u_{0,i}+\nu\omega u_{1,i}+\nu(1-\omega)u_1$ by deletion.
Thus all its normalized links are bounded by
$$
 M=\max\{RL/\eta,RL+\nu(1-\omega)\},\qquad
 R=\max\{(1-\nu)/(1-f),\nu\omega/f\}.
$$
Use (2) and maximize the resulting ratio at $u_1=0,u_0$.
Put $c=2(M+2)/3$. For $u\ge0$, $\chi(u)\ge3(u-1)^2/(2(u+2))$
by comparing second derivatives using $(u+2)^3\ge27u$.
The linear projection of $W$ has squared norm
$z^2 p(P-1)/(P-r)$ times the sum of squared deviations of its
normalized links from one. This follows by testing the projection
against point indicators. By (5) its squared norm is at most
$(1+p')c z^2\log(1/z)$. The linear multiplier of $K$ is $-p'$. The even multipliers
are nonnegative. By the disjoint spectrum, the magnitude of an odd
multiplier of degree at least three is at most $(p')^3$, and the
sum of squared norms in these degrees is at most
$\operatorname{Var} W\le z$. Hence
$$
 \langle W,KW\rangle/z\ge z-p'(1+p')c z\log(1/z)-(p')^3.       \tag{6}
$$

For a failure function $V_i$ with mean $v>0$, ranks give
$q=j_i/P\le1/k$. Its linear contribution to the disjoint covariance
with $W$ is
$$
 -zv\frac{(1-1/P)pq}{(1-p)(1-q)}\sum_j (a_j-1)(b_j-1),
$$
where $a_j,b_j$ are the respective normalized links of $W,V_i$.
This follows by computing the two-point inclusion probabilities.
The inequality $-(a-1)(b-1)\le\chi(a)+\chi(b)$ follows for opposite
signs by writing $a\ge1,b=1-u$, then minimizing the difference at
$a=\exp(u)$. The minimum is zero at $u=0$ and has derivative
$1-\log(1-u)-\exp(u)\ge0$ by the power series. Equal signs are immediate.
The norm on degrees at least two is at most $p'x$, by the
[disjoint multipliers](../slice-exchange/THREE.md). Thus by (5)
$$
 \langle W,K_{j_i}V_i\rangle/z\le
 v(1+x(1+p')\log(1/z)+p'(1+x)\log(1/v))+p'x\sqrt{v/z}.          \tag{7}
$$
The same inequality holds by continuity at $v=0$ and directly for
$j_i=0$. All slice ranks used here are at most $P/2$.

## 4. Scalar verification

Average (3) against $W/z$ and use (6) and (7). By concavity,
$\sum\pi_i v_i\log(1/v_i)\le l\log((1-S)/l)$ and
$\sum\pi_i\sqrt{v_i}\le\sqrt{(1-S)l}$. Set $H_*=(1-S)/B$.
For the small values of $w$ in the theorem this implies
$$
 \xi\le w\left(C_0+C_1\log(1/w)+C_2\log(1/(\eta w))
                         +C_3\log(H_*/w)\right)+C_4,            \tag{8}
$$
where one may take
$$
 Z=\frac{Fx}{2(1-x)},\qquad
 C_0=\frac{F+Z+(1-F)/(1-y)}{1-E},\quad
 C_1=\frac{1-x\xi}{\omega}(1+p')c,\quad C_2=J(1+p'),\quad
 C_3=J(1+x)/\omega,\quad C_4=p'\sqrt{H_*J/\eta}+x^2/\omega^3.
$$
Here the cost of the higher odd degrees after division by $Bx$ is
$(1-x\xi)(p')^3/x\le x^2/\omega^3$.
Also $0\le(F-E)/x\le Z$ by the product-ratio bound in
[GAP §4](GAP.md#4-scalar-bounds-used-above),
$\log(F/E)\le x^2/(2(1-x))$. Hence
$(J-(1-x\xi)\eta)/x\le C_0$. The other terms use
$\eta w\le z\le w$, (4), and monotonicity of $s\log(C/s)$
for $s\le C/\exp(1)$. Here $H_*>1$, $J<2$, $w\le1/16$ suffice.

[The rational checker](entropy.py) rules out (8) on the indicated
rectangles using the proposed upper endpoint of $w$. It takes
$D$ increasing in rank and decreasing in row count, $F$ decreasing
in both, as proved in GAP §4. The infinite-row endpoint for $D$ is
$(1-1/r)^r$ and the infinite-rank endpoint is $(1-1/m)^{m-1}$.
The joint lower endpoint for $F$ is bounded below by $.3678794$.
For $\eta$ use
$$
 1-\eta=\frac{x((1-x)(F-E)/x+E(\xi-1))}{(1-E)(1-x\xi)}.
$$
The code uses $B=F(1-y)/(1-yF)$, an upper bound $H$ on $H_*$ in the
right-hand side, and a companion lower bound $H_0\le H_*$ on each
rectangle to explicitly assert the side conditions $H_0\ge 1$ and
$3Jw<H_0$ (ensuring $H_*>1$ and $s\le C/\exp(1)$).
All logarithms are bounded above by binary reduction and the positive
power series for twice the inverse hyperbolic tangent with a geometric
tail. Integer square roots give upper bounds after rounding up.

For $4\le m\le14$ the checker uses
the [earlier two-operator estimate](GAP.md) directly. Write
$u=(1-b(m,t))u_0+b(m,t)u_1$ and $w\le M_0u$. In that estimate use
$C,J_0$ for the bounds on $\mathbb E R/w,\mathbb E R^2/w$,
respectively, dropping the factor $M_0$ from both old bounds.
Putting $v=\mathbb E R/w$ gives
$$
 b(m,t)\le (1+x/2)wv+(3x/4)\sqrt{M_0(J_0-wv^2)}.
$$
The three signs checked by the function named `small` ensure that the
right side increases up to the proposed endpoints in $w,v$ and is
strictly below $b(m,t)$ there. This finishes the proof.
