# The first projection stays nonzero uniformly

For $k=m+1\ge5$, $r\ge3$, suppose LS holds at $(k-1,r)$,
$(k,r-1)$ and $(k-1,r-1)$. Use the assumptions and notation of
[the clique estimate](../selector/CLIQUE.md). We study a pair with
score at least the chord, other than the clique.

Reduce the lower indicator to achieve equality. One can remove
maximal lower sets in the shift order one at a time and leave the
last affected set fractional. Every threshold gives a shifted
subfamily of the original lower layer. We have
$$
 x=1/m,\quad y=1/r,\quad \rho=x/(1-xy),\quad
 b=b(k,r),\quad B=b(m,r),\quad a=1-b,\quad A=1-B,\quad \delta=B-b,
$$
$$
 g=a+be,\qquad h=a(1-e),\qquad T=AG+B\widehat H,\qquad
 \mu=\mathbb E T=A+\delta(1-e).
$$
The hat averages over one deletion. Use $N=kr-1$, $p=r/N$, and set
$$
 L(X)=\sum_{i\in X}c_i,\qquad
 c_i=\frac{N-1}{N-r}\frac{\mathbb E[T\mid i\in X]-\mu}{b},
 \qquad v=\mathbb E L^2.
$$
Thus $bL$ is the orthogonal projection of $T$ onto the centred
linear functions. Indeed the coefficients sum to zero and testing
against each label gives equality of the inner products. Also
$v=s\sum_i c_i^2$ where $s=r(N-r)/(N(N-1))$.

**Claim.** $v>1/1000$. This removes a degeneracy as the number of
rows grows and the lower density tends to the star density.

## 1. The lower rank and the graph base

The [shadow chord](../../src/Erdos1020General/TwinChord.lean) with
coefficient one shows that $g\le1-D$ implies $h\le1-E$,
where $E=b/(1-y+by)$ and $D=(1-y)E$. It applies to the support of
the trimmed indicator by insertion. On the score line $g<1-D$ is
therefore impossible. Consequently
$$
 e\ge e_*=yE\ge y/4.
$$
On the complement of any member of $G$, if the upper density
exceeds that of the star, LS$(m,r)$ forces the lower density
below its star value. Otherwise use the shadow chord again.
Thus $K\widehat H\le 1-B/(1-y+By)$ there. See the
[formal counting argument](../../src/Erdos1020General/ChordMass.lean).

For completeness LS$(k,2)$ holds for every $k\ge2$. If $j$ vertices
belong to $H$ then $j\le k-1$ and the graph outside those vertices
has no $d=k-j$ disjoint edges. On $n=2k-1-j$ vertices, a shifted graph
of this kind omits some $\{i,2d+1-i\}$ with $1\le i\le d$.
If $2d>n$ take $i=1$, treating the out-of-range pair as missing.
Every edge either meets the first $i-1$ vertices or lies within the
next $2d-2i+1$. The sum of the two resulting counts is convex in
$i$, so the maximum occurs at $1$ or $d$. Thus the number of missing
edges is at least
$$
 \min\left\{\binom k2,\frac{j(4k-3j-3)}2\right\}\ge kj/2,
$$
as required.

## 2. Spectral estimates

Define
$$
 U=(A-KT)/(\rho b),\qquad u=\mathbb E U,\qquad J=(h-K\widehat H)/\rho.
$$
The scale for $U$ here includes $b$. On centred linear functions
the operator $-K/\rho$ is the identity. Its remaining centred
multipliers lie between $-x$ and $x^2$ by the
[disjoint spectrum](../slice-exchange/THREE.md). Using
$\operatorname{Var}T\le1/4$ and the clique estimate, we obtain
$$
 (1-xy)(1+x)A^2 e(1-e)\le b\langle T,U\rangle
 \le b\mu u+b^2v+x^2/4,\qquad
 u=-\delta(1-e)/(\rho b).                                      \tag{1}
$$
In particular, $b^2v\ge .0075x+.11e$. To see this,
$1-e>.396$ by the clique estimate, $A\ge37/64$,
and $\delta\ge x^2/(6(1+x))$. Thus the contribution from
$-b\mu u$ is at least $.070x(1-e)$, the first term of (1)
is at least $.13e$, and $x^2/4\le x/16$.

Suppose $v\le .001$. This forces $x<.024$ and $e<.0017$.
For $x\le x_0$ use
$B\le .368(1+x_0/(2(1-x_0)))$ as in the clique estimate.
Substituting in (1) gives
$$
 b^2v\ge
 \left(\frac{(1-B)(1-x_0/3)}{6(1+x_0)}-x_0/4\right)x
 +\left((1-B)^2\cdot .9983-x_0/6\right)e.
$$
Taking $x_0=.024$ first gives $x\le2v$. Then $x_0=.002$ gives
$x\le1.5v$, $e\le .4v$ and hence $y\le1.6v$.
In this range $.367<b<B<.369$, since
$b=E(1-y)/(1-yE)\ge (1-y)/\exp(1)$. We have $h>.630$.

By (1), insertion, and $U\ge0$ on $G=1$,
$$
 0\le\langle\widehat H,U\rangle\le\langle T,U\rangle<.371v,
 \qquad |u|\le .60v,\qquad
 \mathbb E U^2\le u^2+v+x^2/(4b^2)<1.006v.                     \tag{2}
$$
The first projections of $G$ and $\widehat H$ have nonnegative
inner product. Their centred coefficient vectors are ordered the
same way by shifting. Hence the squared norm of the first projection
of $\widehat H$ is at most $b^2v/B^2$. Thus
$\|J\|_2^2\le v+x^2/4<(1.001)^2v$.

## 3. A fourth moment contradiction

Take $X$ uniform, $i$ uniform in $X$, $Y=X-i$, and
$R=L(X)-x c_i$. The boundary measure $P$ of [MEASURE.md](MEASURE.md)
gives the exact identity
$$
 \mathbb E[H(Y)U(X)R]=(1-x)\mathbb E[PU]+(1-xy)hv+
                 (x/b)\mathbb E[J(A-T)L].                      \tag{3}
$$
Indeed, condition on $Y$ and a disjoint upper row $Z$, then expose
$i$ uniformly on the $(m-1)r$ unused labels. Its mean coefficient
is $-(L(Y)+L(Z))/((m-1)r)$. Substitute this in
$r\mathbb E[H(Y)c_i U(X)]$, using
$\mathbb E[H(Y)\mid Z]=h-\rho J(Z)$ and
$\langle T,L\rangle=bv$. Rearrangement gives (3).
Since $PU\ge0$ and $|A-T|/b\le2$, Cauchy gives
$\mathbb E[H(Y)U(X)R]>.626v$.

Write $f=(N-1)/(N-r)<1.002$. The largest $c_i$ is at most
$fB/b<1.01$. For a lower bound, write $h_i,h_{\neg i}$ for the conditional
lower densities and use insertion to get
$$
 \mathbb E[T\mid i\in X]\ge (A+By) h_{\neg i}+B(1-y)h_i
 \ge (A+By)h/(1-(r-1)/N).
$$
The last step uses $B\ge r/N$. Hence $c_i\ge-1$ since $\mu\le a$.
For $j=r,r-1$ the fourth moment of $L$ on the $j$-slice is at most
that for $j$ independent draws with replacement. To see this,
extend the distinct sampled labels to a uniform $j$-set by adding
random unused labels. Conditional on this set the expected sum with
multiplicity is the plain sum by symmetry. Now apply Jensen.
The independent fourth moment is at most
$f(1.01)^2v+3 f^2v^2<1.03v$ by expansion. Since
$R=(1-x)L(X)+xL(Y)$ this also bounds $\mathbb E R^4$.

Finally Cauchy for the nonnegative weight $H(Y)U(X)$ gives
$$
 (.626v)^2 <\mathbb E[H(Y)U(X)]\,\mathbb E[H(Y)U(X)R^2]
 \le .371v\sqrt{1.006v\cdot1.03v}.
$$
This is impossible. The [rational check](small.py) verifies the
rounded scalar comparisons.
