# A finite gap at the clique

**Claim.** Let $k=m+1\ge5$, $r\ge3$ and assume LS$(m,r)$.
For a shifted matching-free pair $G,H$ with insertion on $N=kr-1$
ordinary points, use densities $g,h$ on ranks $r,r-1$.
Let $b=b(k,r)$ be the [lower weight](REASSIGN.md), $a=1-b$.
If $ag+bh\ge a$, either the pair is the clique or
$$
 h\ \ge\ (1-g)a/b\ >\ 1-2/\exp(1)\ >\ .264 .
$$
This holds at $k=5$ given the [four-row step](../chord/FOUR.md).
It bounds both layers of any first counterexample. A sharper inequality
at individual parameters is (4) below.

The proof adapts the initial variance estimate in
[Iarovikova et al., Appendix E.4](https://arxiv.org/abs/2612.23446).
The correction from the lower-layer lift helps at finite rank.

## Two restrictions

Put $x=1/m$, $y=1/r$, $\rho=r/(mr-1)=x/(1-xy)$,
$B=b(m,r)$, $A=1-B$ and $\delta=B-b$. We have
$1/3\le b<B\le27/64$ by the estimates below.
If $g=1$, the partition condition forces $H$ empty. Otherwise reduce
the indicator of $H$ by a constant factor in $(0,1]$ to give it mean
$h=(1-g)a/b$. Throughout the proof $H$ refers to this rescaled function.
This keeps its support and only lowers every upper bound we use on it.

Let $K$ average over a uniform disjoint $r$-set and $\widehat H$ over
deletion of one uniform point from an $r$-set. Put
$$
 T=AG+B\widehat H,\quad V=G-\widehat H,\quad
 U=(A-KT)/\rho,\quad t=h/a,\quad e=1-t.
$$
Since $0\le\widehat H\le G$, we have $V\ge0$, $\mathbb E V=e$,
$0<t\le1$ and $\mu=\mathbb E T=A+\delta t$.
On $G=1$ the smaller inequality applied off the row gives $U\ge0$.

For a lower row $Y$ with $H(Y)>0$, its complement on $mr$ points
has no $m$ disjoint members of $G$. Choose the largest point in that
complement. The two sections of $G$ at this point form an admissible
smaller pair by shifting. Write $c$ for the density of its link.
This link contains all members of the original lower family there
that avoid the largest point, by insertion. Hence $c\ge h_Y$, the
average of $H$ on the complement, since deleting the largest point
can only increase the density of a shifted family. With $g_Y$ the
corresponding density of $G$, the smaller inequality gives
$$
 g_Y\le (1-x)(1-Bc/A)+xc
       \le 1-x-(B-x)h_Y/A .
$$
Averaging first over extensions of $Y$ and then over a disjoint
$r$-set gives the uniform $r$-set off $Y$. A further deletion
gives the uniform $(r-1)$-set there. Thus averaging $U$ over extensions
of $Y$ gives at least $x(A-h_Y)/\rho$. Since
$A-K\widehat H=A KV+\rho U$, this yields
$$
 \langle\widehat H,U\rangle\ge\alpha\langle\widehat H,KV\rangle,
 \qquad \alpha=\frac{xA}{\rho(1-x)}.                         \tag{1}
$$

## Squeezing one mixed moment

Set $M=\langle T,U\rangle$. In $T=\widehat H+AV$ use (1), and
keep the fraction $\rho\alpha/A\le1$ of the second contribution.
Then
$$
 M\ge\alpha A\langle V,K(1-V)\rangle
 \ge C et,\qquad C=(1-xy)(1+x)A^2 .                        \tag{2}
$$
Indeed $K$ is self-adjoint and its largest nonconstant positive
eigenvalue is
$P=x^2(1-y)/((1-xy)(1-2xy))\le x^2$, so the inner product is at
least $(1-P)et$, using $0\le V\le1$. The first inequality of (2)
also retains a surplus of $(A-\rho\alpha)\langle V,U\rangle$.

The smallest eigenvalue of $K$ is $-\rho$, so
$$
 M\le\operatorname{Var}T-\mu\delta t/\rho .
$$
The squared norm of the deletion lift on centred functions is
$L=(1-y)(1-xy)$. These three spectral assertions follow from
[the finite harmonic formulas](../slice-exchange/THREE.md) in
degrees one and two and the decreasing magnitudes afterwards.
Thus $\mathbb E\widehat H^2\le h^2+Lh(1-h)$, since $H^2\le H$.
Using $G\widehat H=\widehat H$ gives
$$
 \operatorname{Var}T\le t(ab+\delta^2 e)-B^2(1-L)h(1-h).     \tag{3}
$$
Combining and dividing by $t>0$ proves the finite estimate
$$
 C e+B^2(1-L)a(1-h)+(\mu/\rho-\delta e)\delta\le ab .        \tag{4}
$$
One may replace $C$ by $(1-xy)A^2(1-P)/(1-x)$ in (4).

## Scalar bounds

Write $U_m=(1-1/m)^{m-1}$, $u=1/\exp(1)$. By [the elementary
product estimates](GAP.md#4-scalar-bounds-used-above), $B\ge1/3$, and if
$D=\binom{m(r-1)}r/\binom{mr-1}r$ then
$$
 D^{-1}=U_m^{-1}\prod_{j=1}^{m-1}
  \left(1+\frac{j}{m((m-1)r-j)}\right)
 \ge U_m^{-1}(1+1/(2r-1)).
$$
The last step keeps the linear terms and uses convexity at the average
$j=m/2$. Since $1/B=1/D-1/(r-1)$ this proves $B\le U_m$ when
$U_m\le(r-1)/(2r-1)$. This holds for $r\ge4$ by $U_m\le27/64$,
and for $r=3,m\ge7$ by $U_7<2/5$. Check the three remaining
values directly. In the ratio of $D$ to its analogue at $m+1$,
the product given in the same elementary estimates has increments
$i/((m(r-1)+i)((m-1)r+i))$ for $0\le i<r$.
Their sum is at least $1/(2m(m+1))$ by bounding each denominator
by $m(m+1)r(r-1)$. The ratio $B/b$ is at least as large.
Thus $x^2/(6(1+x))\le\delta<9/100$.

Suppose $h\le z=1-2u$. Since $1-L\ge y$, (4) implies
$$
 (1+x)(1-xy)A^2(1-z/a)-ab+
 \frac{((1-xy)A-.09x)x}{6(1+x)}+
 \frac{y a(1-z)}9\le0.                                     \tag{5}
$$
The left side decreases as $b,B,z$ increase in the ranges used here.
At $m=4$ substitute $b=U_5$, $B=U_4$, $z=.266$. At both $y=0,1/3$
the result exceeds $.0015$.

For $m\ge5$, substitute
$b=u(1+x/2)$ and $B=u(1+x/(2(1-x)))$, keeping $z=1-2u$.
These upper bounds use $U_{m+1}\le u(1+x/2)$, since
$\log(1+x)-x+x\log(1+x/2)$ vanishes at zero and has derivative
at least $2x/(2+x)-x/(1+x)\ge0$. At each endpoint $y=0,1/3$
multiply (5) by $a(1+x)(1-x)^2$. The resulting polynomial has
bidegree at most $(6,3)$ in $x,u$. Its Bernstein coefficients on
$[0,1/5]\times[.367,.368]$ are positive except for the expected
zero face $x=y=0$. The smallest positive coefficient exceeds $.0018$.
[clique.py](clique.py) checks these signs over the rationals using
interpolation and also checks the small cases and bounds on $u$.
Linearity in $y$ and $x>0$ give a strict contradiction.
