# Moment restrictions at the first $k-1$ labels

Use [SYSTEM](SYSTEM.md) throughout. The tests in this note apply in the
remaining region named star, after excluding the star itself. We continue
to allow one fractional lower row. Indicator computations may always be
made with a shared uniform threshold. All quantities used as global
multipliers are deterministic, with averaging over this threshold included.

## 1. Costs and point coefficients

Let $t=r-1$, $m=k-1$. Mark the first $m$ labels and call the other $kt$
ordinary labels the exterior. Use $P=xkt/r=(1+x)(1-y)$ for their scaled
population. Write $M_j=s\sum_{i\le m} c_i^j$, $N_j=s\sum_{i>m}c_i^j$.
Thus $M_0=s_0$, $yN_0=s_0P$, $q=M_1/s_0$, and the two means are
$q,-\tau q$. Put $l=c_m$, $z=c_{m+1}$. These are `sep` and `z`.
We have $q\ge0$, $q\ge l\ge z\ge-\tau q$, and $q\le C'$ in
[SYSTEM](SYSTEM.md). Write $C_u$ for the constant upper bound on $C'$
in that note, and $J_u$ for the analogous bound on $J_0$.

On each of the two layers $j=0,1$ let $u_j$ be the acceptance probability
conditional on no marks. These are `z0,z1`. Given a uniform exterior
$(t-j)$-set, let $d_j$ be the number of marks that fail on adding
that mark, and also the distinguished last point if $j=1$. Put
$t_j=\mathbb E d_j/m$, $p_j=\Pr(d_j>0)$. The latter is exactly the
failure probability at the last mark since the failed marks are a suffix.
Consequently
$$
 u_0\ge u_1,\quad t_1\ge t_0,\quad p_1\ge p_0,\quad
 xp_j\le t_j\le p_j\le 1-u_j .
$$
For the last inequality, delete a uniform ordinary point from a successful
exterior row and replace it by the last mark.

The probabilities of exactly zero and exactly one mark on the two layers are
$$
 (D,E),\qquad (E,T_1),\qquad
 T_0=\frac{1-E}{1-y}=\frac{a E}{b},\qquad
 T_1=E\frac{1-y}{1-y+xy}.
$$
Multiply upper and lower masses by $a/b$ and $1$, respectively.
The total failure masses on rows containing marks become
$$
 w_0=(1-E)u_0-a(e-e_*),\qquad w_1=Eu_1+a(e-e_*).
$$
They dominate $T_0 t_0,T_1 t_1$ and sum to $W=(1-E)u_0+Eu_1$.
Put $D_0=A/a$, $D_1=B(1-xy)/b$. The exact point budget is
$$
 s(C'-c_i)=\frac A b\Pr(G=0, i\in X)
                +D_1\Pr(H=0, i\in Y).                           \tag{1}
$$
This follows by subtracting the conditional deletion identity in SYSTEM
from the definition of $c_i$, using $1-yn=(1-y)(1-xy)$.
Sum (1) over marks. Count one mark for a singleton and between two
and $r-j$ for every other failed marked row of layer $j$. This gives
$$
 \sum_j D_j(2w_j-T_jt_j)\le s_0(C'-q)
 \le \frac{D_0w_0+(1-y)D_1w_1}{y}.
$$
At the last mark alone, keep just the singleton failures to obtain
$s_0(C'-l)\ge\sum_j D_j T_j p_j$. For all marks at once, subtract
these singleton contributions separately in (1). The resulting
nonnegative measure on the marks has moments
$$
 C'M_i-M_{i+1}-\sum_j D_j T_j\mathbb E[
 c_{\rm mark}^i\mathbf1_{\rm failure}\mid\text{one mark, layer }j].
$$
Use its Gram matrices with weights $1,C_u-c,c-l$.

## 2. Selector cost off an exterior row

Put $\beta=b(m,t)$, $\pi=(1-\beta)u_0+\beta u_1$.
By [GAP](../selector/GAP.md) and [ENTROPY](../selector/ENTROPY.md),
$\pi>1/(2k)$ and $W>1/25$. Since $1/3\le E$ and $\beta\le1/2$,
we have $\pi\ge3W/4$. We split $\pi$ at $.03,.14,.26,1$.

Let $R_j(d)$ be the reassignment weight in GAP. It is zero at zero.
On $1\le d\le m$ both $R_j(d)$ and $R_j(d)^2$ are convex sequences.
Indeed $R_j$ is proportional to a falling factorial of order $t-j$,
evaluated at consecutive integers at least $t-j$. The forward
differences through order two are nonnegative, which is preserved by
squaring. For $h=1,2$ their expectations are at most
$$
 \frac{(b_j^h-x)p_j+(1-b_j^h)t_j}{1-x},\qquad
 b_0=D(m,t),\quad b_1=F(m,t)
$$
by the chord on $[1,m]$. Here $D,F$ have the meanings of ENTROPY.
Let $R_h^+$ be the average of these two bounds with weights
$1-\beta,\beta$. Put $a'=1+x/2$, and write $w=\min(\mathbb E R,\beta/a')$
for the similarly mixed mean, truncated at $\beta/a'$.

For a lower endpoint $L$ of the interval for $\pi$ the following is PSD.
$$
 \begin{pmatrix}
 R_2^+& w & \beta-a'w\\
 w&1&0\\
 \beta-a'w&0&(9x^2/16)(1-L)/L
 \end{pmatrix}.                                               \tag{2}
$$
Indeed, the centred operator estimate in GAP and Cauchy give
$\beta-a'\mathbb E R\le(3x/4)\sqrt{(1-\pi)\operatorname{Var}(R)/\pi}$.
Replacing the mean by $w$ leaves a nonnegative left side and cannot
decrease the allowed variance. The same proof gives (2) with $L=\pi$.
Multiplying its last row and column by $\pi$ avoids a variable denominator.

For a fractional lower indicator use the averaged function $R$ in the
operator estimate, and Jensen when bounding its second moment. Off any
exterior row of positive acceptance, the smaller matching condition holds
for all thresholds since this row belongs to the original family.
All nested deletions followed by insertion of a mark succeed at every
threshold. They are strict predecessors in the shift order, so they
are fully present even when the exterior row is fractional. These
observations justify both support statements in GAP.

## 3. Selector cost at an exterior label

Fix an exterior label $i$. Denote by $u_{ji}$ the exterior acceptance
probability on layer $j$ conditional on containing $i$. Denote by
$t_{j,-i},p_{j,-i}$ the normalized failure count and probability of
positive count conditional on the singleton tail omitting $i$. Here
$$
 o_j=1-\frac{t-j}{kt}=1-\frac{x(1-(1+j)y)}{P}
$$
is its probability of omission. Write $d=D(k,t)$, $f=F(k,t)$,
$\alpha_0=d,\alpha_1=f$. For $Y'=1/t$ put
$$
 a_0=\frac{d}{1-Y'},\qquad a_1=\frac{f(1-Y')}{1-Y'+xY'}.
$$
The selector function when all marks and $i$ are deleted is
$$
 R_j^*(h)=\frac{\binom{kt-1-t+j}{m-h}}{\binom{kt-1}{m-h}}.
$$
Its values at $0,1,m$ are $\alpha_j,\alpha_j+xa_j,1$ by cancellation.
This is the weight when $i$ would fail and $h$ marks fail. When $i$
would succeed all marks succeed and the actual cost is zero.
By convexity, an upper bound on the mean increase above $\alpha_j$
before subtracting for success at $i$ is either of
$$
 Q_j(T,V)=(1-\alpha_j)T,\qquad
 Q_j^+(T,V)=(1-\alpha_j)T-
        (1-\alpha_j-a_j)\frac{x}{1-x}(V-T).
$$
Here $T=t_{j,-i},V=p_{j,-i}$. The second bound uses the chord from
$1$ to $m$ and the exact value at zero. In particular
$1-\alpha_j-a_j\ge0$. Applying the reassignment lemma as in
[ENTROPY §1](../selector/ENTROPY.md) gives, with either choice,
$$
 (1-f)u_{0i}+fu_{1i}\le \frac{1-f}{d}Q_0+Q_1.                 \tag{3}
$$
We can replace $V$ by $(p_j+o_j-1)/o_j$ from below, and $T$ by
$t_j/o_j$ from above. Call the resulting right hand side $L_0$
or $L_1$, respectively. Both apply at every exterior label.

In (1) retain exterior and singleton failures for each exterior $i$.
Let $a_{ji}$ be the probability of failure and containing $i$ conditional
on a singleton. Dividing by $s$ gives
$$
 C'-c_i\ge \eta(1-Bxy-Au_{0i}-B(1-xy)u_{1i})
                +\sum_j D_j T_j a_{ji}/s,\qquad
 \eta=E/(s_0(1+x)b).
$$
Now $f\ge E\ge b$ by the monotonicity of $F$, and insertion gives
$u_{0i}\ge u_{1i}$. Hence
$Au_{0i}+B(1-xy)u_{1i}\le a((1-f)u_{0i}+fu_{1i})/(1-f)$.
In particular
$$
 z\le C'-\eta(1-Bxy)+\eta a L_h/(1-f),\quad h=0,1 .           \tag{4}
$$
In the code these bounds are `link_upper` and `sharp`.

We sum the pointwise differences in (3) and in the exterior budget
against $s$ times squares in the basis $(y,c_i,c_i^2)$. Keep
$T=(t_j-a_{ji})/o_j$ in (3) and use the lower bound for $V$.
The moments of $a_{ji}$ are the conditional singleton failure moments
of $P_l-c_{\rm mark}^l$. Those of $u_{ji}$ are the exterior
acceptance moments of $P_l$, multiplied by $kt/(r-j)$. All
degree-zero sums are stored with an extra factor of $y$.

On each exterior slice, with zero or one mark fixed, the acceptance
link is decreasing in the label. This gives nonnegative covariance with
the coefficient $c_i$. If $\Delta_1,\Delta_2$ are the covariances with
$c_i,c_i^2$ then, with $d'=-\tau q$ the exterior mean,
$$
 (-J_u+d')\Delta_1\le\Delta_2\le(z+d')\Delta_1 .
$$
Indeed $(z-c)(c-d')$ has nonnegative covariance with any increasing
weight in the coefficient order. It suffices to check final segments
in increasing order. Above $d'$ its terms are nonnegative and their
overall mean is nonpositive. Below $d'$ the function is increasing
and negative, so a lower initial segment has at most the overall mean.
Reflect to get the other inequality. Average over the possible marks.
On the mark itself, failure has nonpositive covariance with $c_i$.

## 4. Ordered power moments

We use ordinary and interval-weighted moment matrices on the two label
groups and their centred variances
$$
 V_m=M_2-s_0 q^2,\qquad V_a=N_2-s_0\tau q^2 .
$$
For the marks $M_2/s_0\le (C'+l)q-C'l$ by the interval bound.
The Gram named `top indicator` uses $c,c^2,c\mathbf1_{\rm marked}$.
Exterior centred moments $v_j=s\sum_{i>m}(c_i+\tau q)^j$ have
$v_2=V_a$. The constraints at orders three and four are the ordinary
moment and support bounds on $[-J_u+\tau q,z+\tau q]$.
For example $v_3+J_uv_2\ge0$.

For $Z=l$ or $z$, $C=C_u$ or $C'$, and $d'=-\tau C$,
$$
 S_3\le 2d' v+(C-d')^2s_0q+Z(v-s_0(1+\tau)C^2).
$$
Sum $(c_i-Z)(c_i-d')^2$ with weights $s$. Exterior terms are
nonpositive. On the marks the square is at most $(C-d')^2$.
Use $S_1=0$ and $N/m=1+1/\tau$. Taking $d'=0$ in the same argument
gives $S_3\le C^2s_0q+Z(v-s_0 C^2)$, since $|c_i|\le C$ on marks.

## 5. Conditional moments and disjoint averaging

In [traces.py](traces.py) the expression `term(t,j,h,p,us)` means the
conditional moment of state $t$ given $j$ marks, with factor
$c_{\rm mark}^h P_p$ and the indicated fields. Use $h=0$ unless $j=1$.
Lower powers use $Y$, upper powers use $X$, and fields use $X$
in both cases. The additional state q means $1-H$ on $Y$.
Conditional total powers are ordinary sampling without replacement
from the exterior, plus an independent uniform mark for $j=1$.

To compute raw moments of state w, delete the unique mark with
probability $j y$. In that branch start with $H$ on an exterior
lower row, then add a uniform mark. Otherwise start with $H$ on
a lower row with $j$ marks and insert a uniform unused exterior label.
Its $l$th mean power is
$$
 \frac{N_l/s-P_l(Y)+j c_{\rm mark}^l}{kt-(r-1-j)} .
$$
These are exactly the two terms in `inserted`. To recover the moments
on at least two marks, subtract the contributions at counts zero and
one from the pooled moments. Use the same nonnegative weights as in
SYSTEM on all three parts. In the lower residual test the conditioning
count is determined by $Y$ as required.

Finally adjoin the two indicators of counts zero and one on $X$ to
the first disjoint band of SYSTEM. For the upper count $M$,
$\mathbb E M=1/n$, $\operatorname{Var}M=s_0(1-y/n)$.
By symmetry each indicator has linear projection proportional to the
centred count. The covariance of $T$ with the count is $b s_0 q$.
The covariance of $\widehat H$ with the count is the variable `anchor`.

Write $D'=D(m,r)$, $F'=F(m,r)$. Conditional on a first row with one
mark, the probabilities of zero and one marks in a disjoint upper
row are $D',F'$ respectively. Conditional on a first row with no
marks, the probability of zero is $D'-x F'$. These follow from
sampling $r$ out of $mr-1$ labels. The expression for
$(D-D')/\rho$ in the code cancels $x$ using the input
$(B-b)/\rho$. This specifies the whole enlarged band.

All other scalar and outer-product constraints in [marked.py](marked.py)
use sums or products of the nonnegative quantities above, and the
interval endpoints in SYSTEM. In particular $0\le V_a\le v$ and
$V_a+s_0(1+\tau)q^2=v-V_m$. The absolute bounds used in checking
are $|M_j|\le C_0^j$ since $s_0\le1$, $|\mathrm{anchor}|\le1$
by Cauchy, and one for the probability variables. The bounds for a
conditional moment are four times the corresponding absolute
expectation bound in [CHECK](CHECK.md), times $C_0^h$ for the
unique mark. Indeed $D\ge(1-y)^r\ge8/27$, $E\ge1/3$ and
$T_1\ge8/27$, so all conditioning events have probability above $1/4$.
