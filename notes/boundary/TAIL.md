# A one-sided fourth moment bound

In the setting of [FIRST](FIRST.md), if $k\ge25$ and $r\ge24$, then
$$
 v>1/16 .
$$
We use the same normalization, in particular $U=(A-KT)/(\rho b)$,
$R=L(X)-x c_i$ for a uniform deletion $i\in X$, and $H=H(X-i)$.
The important point is that $H U\ge0$ on this joint space. Consequently
$$
 \mathbb E[H U R] \le \mathbb E[H U]+\mathbb E[H U(R-1)_+].       \tag{1}
$$
This avoids paying for the left tail of $R$.

Assume $v\le V=1/16$. Write $d=1/24$ so $x,y\le d$.
We use $b_0=.351$, $B_0=.377$, $f_0=1.042$, $C_0=1.045$. Then
$b_0<b<B<B_0$ and $f=(N-1)/(N-r)<f_0$ by the scalar comparisons
in FIRST. Equation (1) there first gives $e<.081$. Keeping the
negative mean term and using $\delta\ge x^2/(6(1+x))$ gives
$$
 B_0^2 v\ge
 \left(\frac{(1-B_0)(1-d^2)\cdot .919}{6(1+d)}-\frac d4\right)x
 + (1-B_0)^2\cdot .919 e.
$$
Here $(1-xy)(1+x)\ge1$. Thus $x\le2v$ and $e\le .4v\le .025$,
and $h>.607$. We have $|c_i|\le C_0$ by the two point bounds
of FIRST, using $B/b\le1+x^2$ as in [the coefficient bounds](../chord/CHECK.md).
Put $K_4=f_0 C_0^2+3 f_0^2 V<1.343$. The comparison with independent
draws and convexity on $R=(1-x)L(X)+xL(X-i)$ give
$\mathbb E R^4\le K_4 v$.

Since $T\ge\widehat H$ and $U\ge0$ on its support, the mean bound becomes
$$
 \mathbb E[H U]\le \langle T,U\rangle\le B_0 v-\gamma x,\qquad
 \gamma=\frac{(1-B_0)\cdot .975(1-d^2)}{6(1+d)B_0}-\frac{d}{4b_0}>.227.
$$
Also $\|J\|_2^2\le v+x^2/4\le (1+d/2)v<(1.011)^2v$. The boundary
identity (3) of FIRST and $|A-T|\le1-b_0$ give the lower bound
$$
 \mathbb E[H U R]\ge (1-d^2)\cdot .607v-\gamma_1 x,\qquad
 \gamma_1=\frac{1-b_0}{b_0}\cdot 1.011 V<.117.
$$

Put $W=U-u-L(X)$. It contains only higher harmonics, so
$\|W\|_2\le x/(2b_0)$. We have $U=R+u+W+x c_i$, $u\le0$, and
$\mathbb E c_i^2=y f v<.053^2$. Pointwise,
$$
 z(z-1)_+\le 4 z^4/27,\qquad (z-1)_+\le z^2/4 .
$$
The first follows by maximizing $(z-1)/z^3$ for $z\ge1$ at $3/2$.
Since $0\le H\le1$, Cauchy gives
$$
 \mathbb E[H U(R-1)_+]
 \le \frac4{27}K_4 v
     + x\left(\frac{1}{2b_0}+.053\right)\frac{\sqrt{K_4 V}}4
 \le \frac4{27} K_4 v+\gamma_2 x
$$
with $\gamma_2=(1/(2b_0)+.053)\cdot .290/4<.108$.
Now $(1-d^2)\cdot .607-B_0-4K_4/27>.030$ and
$\gamma>\gamma_1+\gamma_2$. Together these contradict (1).
All decimal constants here are rational. The comparisons are checked by
[tail.py](tail.py).
