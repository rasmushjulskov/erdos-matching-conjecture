# A uniform finite gap outside the star

Let $k=m+1\ge5$, $r=t+1\ge3$. Work with a shifted family $\mathcal F$
of $r$-sets on $kr$ labels without a perfect matching. The distinguished
label $v$ is last. Use $b=b(k,r)$ and the weighted score of
[the reassignment lemma](REASSIGN.md). Write
$$
 D=\binom{m(t-1)}t/\binom{mt-1}t,\quad F=\frac{tD}{t-1},
 \quad B=b(m,t)=\frac{D}{1+D-F},
 \quad E=\binom{kt}t/\binom{kr-1}t .
$$
Here $D,F$ are the two star failure probabilities in the smaller problem,
and $E$ the lower star failure probability in the original problem.

**Claim.** Assume LS$(m,t)$. Off the first $m$ labels let $u_0$ be the
density of accepted ordinary $r$-sets, and $u_1$ the density of accepted
sets consisting of $t$ ordinary labels and $v$. If
$\mu_b(\mathcal F)\ge1-b$, then either the family is the star meeting
the first $m$ labels, or
$$
 u=(1-B)u_0+B u_1>\frac1{2k}.                                  \tag{1}
$$
In particular this applies at $k=5$ given the
[four-row step](../chord/FOUR.md). At larger $k$
it applies to a first counterexample. It also gives $u_0>1/(2k)$
in the second case since $u_0\ge u_1$ by insertion.

The method adapts [Appendix E.2 of Iarovikova et al.](https://arxiv.org/abs/2612.23446).
The powers from independent bits are replaced by exact hypergeometric
probabilities. The centring operator below is nested averaging between
two different pairs of uniform layers.

## 1. Mass and moments

Let $P$ denote the $kt$ ordinary labels after removing the first $m$
labels. On a $t$-set of $P$ let $d_0$ count the marks whose addition
would fail. On a $(t-1)$-set let $d_1$ count the marks whose addition
together with $v$ would fail. Each mark is one of the removed labels.
For $i=0,1$ put
$$
 R_i=\mathbf1_{d_i>0}
 \frac{\binom{mt-1-t+i}{m-d_i}}{\binom{mt-1}{m-d_i}}.
$$
Write $U_0,U_1$ for the exterior indicators whose means are $u_0,u_1$.
On each of the two pairs of layers give component zero mass $1-B$
and component one mass $B$, taking uniform conditional measures.
Use $U,R$ for the two resulting functions.

The score gained outside the star covers at least the loss on
single-mark rows. Dividing by $b$ gives
$$
 \frac{(1-E)(t+1)}{mt}\mathbb E d_0+
 \frac{Et}{mt+1}\mathbb E d_1
 \le (1-E)u_0+E u_1 \le M u,\qquad
 M=\max\{1,(1-E)/(1-B)\}.                                     \tag{2}
$$
Indeed, the two full exterior masses divided by $b$ are $1-E,E$,
and the two ratios of a specified singleton trace to the empty trace
are $(t+1)/(mt)$ and $t/(mt+1)$. The last step uses $u_1\le u_0$.
If $u=0$, equality of the score to the star forces the star itself.

For $1\le d\le m$ let $R_i(d)$ be the displayed weight at $d$.
For $a=1,2$ the maximum of $R_i(d)^a/d$ occurs at an endpoint.
Indeed with $j=t-i$ the same ratio of binomial coefficients is
$$
 R_i(d)=\binom{m(t-1)-1+d}{j}\big/\binom{mt-1}{j}.
$$
This is nonnegative, nondecreasing and convex on the indicated
integers by Pascal's rule. The same holds for its square. Thus the
line through zero of slope $\max(R_i(1)^a,1/m)$ dominates the
sequence at both endpoints and hence everywhere between.
The endpoint values of
$R_0,R_1$ are $D,F$ at one and both one at $m$. Both $D,F\ge1/m$
by the bounds below. With
$$
 v_0=M\frac{(1-B)m}{(1-E)(1+1/t)},\quad
 v_1=M\frac{B(m+1/t)}{E},\qquad C=\max(v_0 D,v_1 F),
$$
$$
 J=\max\{v_0\max(D^2,1/m), v_1\max(F^2,1/m)\},
$$
we therefore have $\mathbb E R\le C u$, $\mathbb E R^2\le J u$ by (2).

## 2. Two averaging operators

Let $K$ take a row of $U$, choose the output layer of $R$ with the
stated weights independently, and take a uniform disjoint set there.
Let $L$ instead preserve the component index and delete a uniformly
chosen ordinary point. Both send the stated input distribution to the
stated output distribution. Equation (2) of [REASSIGN.md](REASSIGN.md)
gives $KR\ge B$ on $U=1$, and $LR=0$ there by shifting.

On centred functions the operator norm of $K+L/(2m)$ is at most
$3/(4m)$. Here is a verification. Between uniform slices of ranks $a,c$
in a universe of size $n=kt$, the disjoint averaging multiplier is
$(-1)^d Q_a Q_c$, with $Q_a^2=\binom ad/\binom{n-a}d$ in harmonic
degree $d$. For nested averaging to the smaller set it is $Q_c/Q_a$.
These follow from deletion and norm counting as in
[the finite harmonic calculation](../slice-exchange/THREE.md).
Missing directions contribute zero. On the centred component of the
two layer constants the scaled operator $mK+L/2$ has norm $1/2$.

Put $y=1/t\le1/2$, $z=1/m\le1/4$. For degree one, set
$h^2=(1+y)/(1-zy)$, $l^2=(1-y)/(1+zy)$ and $w=h^2-1\le5/7$.
After conjugating by square roots of layer probabilities the matrix
of $-mK-L/2$ is
$$
 T=\begin{pmatrix}
 (1-B)h-1/(2h)&\sqrt{B(1-B)}hl\\
 \sqrt{B(1-B)}&(B-1/2)l
 \end{pmatrix}.
$$
Now $l^2\le b'=(5-3w)/(5+2w)$ and $1/3\le B<1/2$. The diagonal
entries of $9I/16-T^TT$ are bounded below by
$$
 P_0=9/16-4w/9-1/(4(1+w)),\qquad P_1=9/16-b'(1+w)/4.
$$
The square of the off-diagonal entry is at most $8b'w^2/81$
since $B(1-B)^3\le8/81$. Both diagonal bounds are positive.
The numerator of $P_0 P_1-8b'w^2/81$, over
$20736(w+1)(2w+5)$, is
$10125+7875w-18250w^2-8020w^3-768w^4$.
It is concave and positive at both endpoints.

For $d\ge2$ the disjoint norm is at most $1/m^2$. Indeed each
available $Q_a$ is nonincreasing with $d$ since $a\le n/2$.
In degree two the three values of $m^2 Q_a^2$ for
$a=t+1,t,t-1$ are bounded above by
$$
 A_0=\frac{1+y}{(1-y/4)(1-y/2)},\qquad
 A_1=\frac{1-y}{1-y/4},\qquad A_2=(1-y)(1-2y).
$$
They are in decreasing order. The disjoint block is an outer product,
so its squared norm times $m^4$ is at most
$(2A_0+A_1)(2A_1+A_2)/9\le1$. Clearing denominators, the difference
from one is $y(8y^4-36y^3+79y^2-138y+168)/(9(4-y)^2(2-y))\ge0$.
As nested averaging is a contraction, $mK+L/2$ has norm at most
$1/m+1/2\le3/4$ on these degrees. This proves the operator bound.

## 3. Excluding a small positive exterior

Suppose $0<u\le e=1/(2(m+1))$. Put $x=\mathbb E R/u$,
$a=1+1/(2m)$ and $o=3/(4m)$. Cauchy–Schwarz on the centred functions
and the two identities on the support of $U$ give
$$
 B\le a u x+o\sqrt{(1-u)(J-u x^2)}
 \le a u x+o\sqrt{J-u x^2}.                                   \tag{3}
$$

For $4\le m\le9$, [gap.py](gap.py) supplies rational upper bounds
$C',J'$ for $C,J$ and a lower bound $B'$ for $B$, verifying
$$
 B'-aeC'>0,\qquad (B'-aeC')^2>o^2(J'-eC'^2),\qquad
 a^2(J'-eC'^2)>o^2 C'^2.
$$
The last inequality makes $aux+o\sqrt{J'-ux^2}$ nondecreasing in
both variables on the entire rectangle by differentiation. The first
two exclude (3) at the upper corner. The checks cover $t=2,3,4,5,6$
separately and $t\ge7$ together, using the elementary bounds in §4.

For $m\ge10$, §4 gives $B,b<39/100$, $E>9/25$, $F/E\le7/6$.
Thus $M\le64/61$ and, since $1-E=(1-b)t/(t+b)$,
$$
 \frac{v_0D}{Bm}\le\frac{64}{61}\frac{2/3}{61/100},\qquad
 \frac{v_1F}{Bm}\le\frac{64}{61}\frac{21}{20}\frac76.
$$
Both are at most $9/7$. Since $1/4\le D\le F\le4/7$,
also $J\le(4/7) C\le (36/49)Bm$. Dividing (3) by $B$ gives
$1\le9/14+(3/4)\sqrt{(36/49)(3/10)}<1$. This proves (1).

## 4. Scalar bounds used above

Write $U_m=(1-1/m)^{m-1}$. In the two expressions
$$
 D=\prod_{j=1}^{m-1}\frac{(m-1)t-j}{mt-j},\qquad
 F=\prod_{j=1}^{m-1}\frac{(m-1)t-j+1}{mt-j}
$$
each factor of $D$ increases to its limit in $t$, and each factor of
$F$ decreases. Thus $D\le U_m\le F$. At $t=2$ we have
$D=\binom m2/\binom{2m-1}2=m/(2(2m-1))$, and $F=m/(2m-1)$.
Consequently $1/4\le D\le F\le4/7$. The same product bounds with
$m+1,t+1$ give $E\ge U_{m+1}>1/\exp(1)>9/25$.

For fixed $t$, $D$ decreases in $m$ since
$D^{-1}=\prod_{i=0}^{t-1}((m-1)t+i)/((m-1)(t-1)+i)$ increases.
The same is true of $F$ and $B$, using $1/B=1/D-1/(t-1)$.
In particular $1/B\le(1+u)^{1+1/u}-u\le3$, with $u=1/(t-1)$.
For the last inequality, $(x+1)\log(1+1/x)-\log(3+1/x)$ is zero
at $x=1$ and nonincreasing for $x\ge1$, since
$u-\log(1+u)\ge u^2/(2(1+u))\ge u^2/(3+u)$.

For $t\ge7$ we have $D\le B\le U_m$. Indeed
$$
 D^{-1}=U_m^{-1}\prod_{j=1}^{m-1}
  \left(1+\frac{j}{m((m-1)t-j)}\right)
 \ge U_m^{-1}\left(1+\frac1{2t}\right).
$$
Since $U_m^{-1}\ge64/27>2t/(t-1)$ this proves the upper bound.
For smaller $t$, $B<1/2$ follows by checking $m=4$ and $2\le t\le6$.
For $m\ge10$ the same finite checks at $m=10$ give $B<39/100$
and $U_{10}<39/100$. They apply to $b$ as well.

Finally $F/E\le7/6$. For $t=2$ this reduces to
$m^3+m^2-13m-7\ge0$. For $t\ge3$, first increase $t$ by one and
then increase $m$ by one. In the first ratio each factor of $F$
has quotient
$1+(m-j)/((mt-j)((m-1)(t+1)-j+1))$, so the logarithm of the
ratio is at most $1/(2t(t-1))$. At a fixed rank $h=t+1$ the second
ratio equals that of the corresponding $D$ values. Its factors are
$1+i/((m(h-1)+i)((m-1)h+i))$ for $0\le i<h$. Its logarithm is at
most $1/(2m(m-1))$. The sum of the two bounds is at most $1/8$,
so the ratio is at most $8/7<7/6$.
