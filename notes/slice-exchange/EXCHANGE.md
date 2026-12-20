# Finite exchange inequalities for the two layers

Let $m=k-1\ge2$, $r\ge3$, $t=r-1$, $N=kr-1$ and $Q=[N]$.
Take shifted indicators $G,H$ at ranks $r,t$ such that all extensions of
members of $H$ belong to $G$ and $m$ members of $G$ together with one
member of $H$ cannot partition $Q$. Write $d_U f$ for the mean on the
appropriate layer of $U$, and
$$
s(n,j)=1-\binom{n-m+1}j/\binom nj,
\qquad \lambda=(1-s(mr-1,r))/s(mr-1,t).
$$
Thus $s$ uses $m-1$ centres. Assume the two-layer inequality
$g+\lambda h\le1$ for $m$ rows of rank $r$, and the ordinary matching
bound for $m$ sets of ranks $t,t-1$ on the populations below. The star
wins there by the last-offset crossover, or by counting for rank one.
For $k=3$ these hypotheses follow directly from complementary pairs and
the intersecting-family theorem.

## Deleting a row and an extra point

For every $X\in G$, the restriction of $H$ to $Q\setminus X$ has
matching number below $m$. Otherwise, keep one of the $m$ disjoint
$t$-sets and extend the others with the remaining $m-1$ labels, violating
the partition condition. Consequently for every $v\notin X$,
$$
d_{Q\setminus X}H\le s(mr-1,t),\qquad
d_{Q\setminus(X\cup\{v\})}H\le s(mr-2,t)=:L. \tag{1}
$$
For every $Y\in H$ and $v\notin Y$, put $W=Q\setminus(Y\cup\{v\})$.
A partition of $W$ into $m-1$ members of $G$ and one member of $H$
would extend with $v$ and contradict the condition for $Y$. Thus
$$
d_W G+\lambda d_W H\le 1. \tag{2}
$$
Both deleted-point inequalities are exact at every crossing transposition
of the $(k-1)$-centre star. The selected row then uses just one centre,
and the point outside that replaces it is a noncentre.

A further useful bound on $U=Q\setminus Y$ is
$$
d_U G + w d_U H \le s(mr,r) + w s(mr,t),
\qquad w=\lambda\frac{(m-1)r}{(m-1)r+1}. \tag{3}
$$
Take $v=\max U$. The links of $G,H$ at $v$ in $U$ have no $m$-matching.
Indeed disjoint link sets could each be completed to a $G$-set by
distributing the remaining points, using shifting away from $v$ and
insertion. Apply the smaller matching bounds to the two links on $W$.
The off-$v$ part of the left side equals
$(1-1/m)(d_W G+\lambda d_W H)$, bounded by (2). All three terms are
tight for the star of $m-1$ centres on $U$, proving (3).

## Transposition test

On the rank-$a$ slice, set
$D\phi(A)=\sum_{i\in A,j\notin A}(\phi(A)-\phi(A-i+j))$.
For disjoint uniformly sampled $A,B$ of sizes $a,b$ let $D_{A:C}$ use
only $j\in C=Q\setminus(A\cup B)$. Define
$$
T_{ab}(\phi)=\frac{N-a}{N-a-b}\,
\mathbb E[f_a(A)f_b(B)D_{A:C}\phi(A)],
\quad f_r=G,\quad f_t=H .
$$
For any shifted real test functions $\phi_a$ on the indicated slices,
$$
T_{rt}(\phi_r)\le L\langle G,D\phi_r\rangle,\qquad
T_{tr}(\phi_t)+\lambda T_{tt}(\phi_t)\le\langle H,D\phi_t\rangle . \tag{4}
$$
To see this, condition on $A$ and exclude the swap target $j$ from $B$.
Its exclusion probability cancels the prefactor. Pair the two orientations
of the swap. Each summand is now half the product of the two differences
of $f_a$ and $\phi_a$, times the mean of $f_b$ outside the union of the
two adjacent sets. The product is nonnegative by shifting. When nonzero
one endpoint is selected, so (1) or (2) applies with the other label deleted.

One can choose $\phi_a=D^{-1}(u-\mathbb Eu)$ for any shifted $u$.
Indeed $D$ is the graph Laplacian of a connected graph. Its inverse
on centred functions preserves shifting. To check this subtract the
equations at $S+i$ and $S+j$ for $i<j$. The difference on the left is
$(D'+N I)(\phi_a(S+i)-\phi_a(S+j))$, with $D'$ on the rank-$(a-1)$
slice of $Q\setminus\{i,j\}$. A negative minimum is impossible.
In this test the right sides in (4) become covariances. The finite
exchange calculation is motivated by the product-space correction in
[Zhi Ling, Sections on three colours](https://arxiv.org/abs/2612.27190).

These are necessary conditions. Establishing their sufficiency or
supplementing them to prove the full chord remains a separate step.
