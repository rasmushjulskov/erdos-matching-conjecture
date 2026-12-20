# A boundary measure on the upper slice

Use $N=kr-1$, $t=r-1$, and the shifted pair $G,H$ with insertion and
partition exclusion. Assume LS$(k-1,r)$. Put $B=b(k-1,r)$,
$A=1-B$, $T=AG+B\widehat H$ and $U=(A-KT)/s$ for any scale $s>0$.
Here $K$ averages a uniform disjoint upper row and the hat denotes
a uniform one-point deletion. Then $U\ge0$ on $G$ by the smaller
inequality. This also works for $H$ scaled down as in
[the clique estimate](../selector/CLIQUE.md).

Let $c_1\ge\cdots\ge c_N$ be any real weights, $L(X)=\sum_{i\in X}c_i$.
A useful choice gives the linear projection of $T$ up to scale.
For an upper row define
$$
 P(X)=\frac1r\sum_{j\in X} H(X-j)(L(X)-r c_j)
      =r\widehat{HL}(X)-(r-1)\widehat H(X)L(X).
$$

**Positivity.** Within $X$ the accepted deletions use the largest
labels, by shifting. Their average weight is at most the average
weight in $X$. Hence $P\ge0$. If $P>0$, insertion gives $G(X)=1$.
It follows that both $P$ and $PU$ give nonnegative measures. For
the two-layer star and its linear projection, $P$ is supported on
rows with exactly one centre. There $U=0$ and $L$ is constant.
For the clique $P$ vanishes.

In particular for $p\ge0$ let $D_p=\mathbb E[P L^p]$ and
$R_p=\mathbb E[PU L^p]$. For every $d\ge0$ both Hankel matrices
$(D_{i+j})_{0\le i,j\le d}$ and $(R_{i+j})_{0\le i,j\le d}$
are positive semidefinite. One may also test against other pointwise
features, using any matrix of pairwise products. The scalar test
$R_0\ge0$ is the linear lower-row crossing test in
[the exchange lemma](../slice-exchange/EXCHANGE.md), here applied
against the smaller chord.

## Computing the two sequences

For $S_j(C)=\sum_{i\in C}c_i^j$ with $S_0(C)=|C|$, set
$$
 \Phi_p(Y,C)=\frac1{|C|}\sum_{j=0}^p\binom pj L(Y)^{p-j}
       (L(Y)S_j(C)-t S_{j+1}(C)).
$$
With $Y$ a uniform lower row and $Z$ a uniform disjoint upper row,
$$
 D_p=\mathbb E[H(Y)\Phi_p(Y,Q\setminus Y)],\qquad
 sR_p=\mathbb E[H(Y)(A-T(Z))\Phi_p(Y,Q\setminus(Y\cup Z))].       \tag{1}
$$
In the defining average take $Y=X-j$ and expose $j$ last.
It is uniform outside $Y$ or $Y\cup Z$, respectively. The remaining
factor is $(L(Y)-t c_j)(L(Y)+c_j)^p$, proving (1).
These are finite identities, with no error term at any rank.
The second is a sum of disjoint inner products of functions on the
two individual slices, by expanding $S_j(Q\setminus(Y\cup Z))$.

[The literal audit](audit.py) clears the denominators and computes
both sides independently for $p=0,1,2$. It checks the signs on every
upper row, both order-two matrices, and the zero residual on a star.
It runs through all 2,431 shifted upper ideals at (3,3) with maximal
eligible lower layer and the indicated presets at four other sizes.

These tests are necessary conditions. Their sufficiency for the full
chord remains open.
