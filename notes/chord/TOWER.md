# From one pair of layers to all ground sets

Write $k$ for the size of the forbidden matching, $r$ for the edge size,
$n$ for the ground-set size and $m=k-1$. Put
$$
 S(n,j)=\binom nj-\binom{n-m}j,\qquad q=kr-1.
$$
Assume $k,r\ge2$. The full matching conjecture at this pair of parameters
follows from a single inequality on $[q]$. We include the reduction to
make the size and direction of the induction explicit. Its formal
counterpart ends at [TwinEndBridge](../../src/Erdos1020General/TwinEndBridge.lean).

Call a family shifted if replacing any point by an unused smaller
point preserves membership. In the two-layer problem take shifted
$G\subseteq\binom{[q]}r$, $H\subseteq\binom{[q]}{r-1}$. Require
every extension of a member of $H$ to lie in $G$, and forbid a partition
of $[q]$ into $m$ members of $G$ and one member of $H$. Thus on adding
a last point to each member of $H$ the union is a shifted family without
a $k$-matching. The assertion LS$(k,r)$ is
$$
 |G|S(q,r-1)+|H|\binom{q-m}r\le\binom qr S(q,r-1).              \tag{1}
$$
This formulation of the intermediate bound is used in
[the five-sets project of J. López](https://github.com/Javilop/erdos-1020-five-sets).
If only $G$ is shifted, enlarge $H$ to all lower rows satisfying the two
requirements. It becomes shifted. Indeed, after a shift $j\to i$ in a
lower row, any missing extension would contradict insertion or shifting
in $G$. A matching in its complement can be moved back by replacing $j$
by $i$ in the unique matching edge containing $j$. Thus proving (1) with
both families shifted suffices for the
[Lean statement](../../src/Erdos1020General/TwinSections.lean).

For densities $g,h$ put
$$
 D=\binom{q-m}r/\binom qr,\qquad
 E=\binom{q-m}{r-1}/\binom q{r-1}=\frac r{r-1}D,\qquad
 b=\frac{D}{1-E+D}.
$$
Dividing (1) by $\binom qr\binom q{r-1}$ gives
$(1-E)g+Dh\le1-E$. Equivalently
$(1-b)g+bh\le1-b$. Both the upper clique and the two layers meeting
the first $m$ labels attain equality.

## A shadow observation

For $n-m\ge j\ge2$, take families $A,B$ of ranks $j,j-1$ on $[n]$
with insertion from $B$ to $A$. For any $0\le p\le1$,
$$
 |A|\le p S(n,j)\quad\Longrightarrow\quad |B|\le p S(n,j-1). \tag{2}
$$
Indeed the $j$-sets outside $A$ number at least
$(1-p)\binom nj+p\binom{n-m}j$. Their shadow avoids $B$.
By the Lovász form of Kruskal–Katona, the shadow of a family of
size $\binom uj$ has size at least $\binom u{j-1}$ for real $u\ge j$.
As a function of $\binom uj$ this is increasing and concave on $u\ge j$.
To see concavity, write $b(u)=\binom u{j-1}$, so
$\binom uj=(u-j+1)b(u)/j$. The slope of the graph is
$j/(u-j+1+b(u)/b'(u))$, decreasing because
$b'(u)/b(u)=\sum_{a=0}^{j-2}1/(u-a)$ decreases. The chord between
$u=n-m$ and $u=n$ now gives (2). For $j=1$ the same conclusion
holds since a nonempty lower family would force the entire upper
layer, of size $n>m$.
A version using only integer colex segments is in
[TwinChord](../../src/Erdos1020General/TwinChord.lean).

## Propagating the same coefficient

Take any $r$-uniform family without a $k$-matching on $[n]$, $n\ge kr$.
Shift it first. An elementary shift moves a set only when its new
position is absent. If the shifted family had a matching using a moved
set, transpose the two shifted points in the matching. Any edge still
containing the larger point had its shifted copy present already.
This would give an old matching. Each effective shift decreases the
sum of all labels in all sets, so the procedure terminates.

For $i=q,\ldots,n-1$ let $G_i$ be the restriction to $[i]$, and $H_i$
the link of $i+1$ on $[i]$. By (1) at $i=q$ we can choose $p\in[0,1]$
such that
$$
 |G_i|\le (1-p)\binom qr+p S(i,r),\qquad
 |H_i|\le p S(i,r-1).                                       \tag{3}
$$
Indeed, if $|G_q|\le S(q,r)$ use $p=1$ and (2). Otherwise use
$p=|H_q|/S(q,r-1)$, which is at most one by (1).

Suppose (3) holds. The bound for $G_{i+1}$ follows by adding the two
bounds and using Pascal's identity. In $H_{i+1}$ the deletion of $i+1$
is contained in $H_i$, by shifting $i+2$ to $i+1$. The link of $i+1$
within $H_{i+1}$ has insertion into this deletion, so by (2) its size
is at most $p S(i,r-2)$. Pascal gives the bound for $H_{i+1}$ with
the very same $p$. At the final step this yields
$$
 |\mathcal F|\le(1-p)\binom qr+p S(n,r)
 \le\max\left\{\binom qr,S(n,r)\right\}.
$$
The two constructions show sharpness. For $n<kr$ the whole layer works,
and for $r=1$ at most $k-1$ singletons are allowed. For $k=2$,
complementation on $2r-1$ points gives $g+h\le1$ directly and $b=1/2$.

In particular the use of an ordinary matching bound at smaller rank in
[FIRST](../boundary/FIRST.md) depends only on LS at that smaller rank.
There is no appeal to the desired conclusion at the current parameters.

## The graph base

There is a short direct proof of LS$(k,2)$ for every $k\ge 2$.
Use labels $0,\ldots,q-1$ with $q=2k-1$. The required bound reduces to
$$
 k|H|\le 2\left(\binom q2-|G|\right).
$$
Suppose $\{w\}\in H$. At least one pair $\{i,q-i\}$ with
$1\le i\le k-1$ is absent from $G$. Otherwise these pairs form a
matching off $0$, and replacing $w$ by $0$ in its pair if $w\ne0$
gives a matching off $w$, violating the guard.

Take such an $i$. By shifting, all pairs in $[i,q)$ meeting $[q-i,q)$
are absent. Every point in $[i,q)$ is in some such pair, so every
singleton in $H$ has label less than $i$. Twice the number of these
absent pairs is
$$
 2\left(\binom{q-i}2-\binom{q-2i}2\right)
 =i(4k-3-3i)\ge ik\ge k|H|.
$$
For $H=\varnothing$ equality requires $G$ to be the entire layer.
Otherwise equality forces $i=k-1=|H|$ and no further missing pairs.
The displayed missing pairs are then all pairs outside the first
$k-1$ labels, so the two layers are exactly the star. The inequality
is checked in [GraphChord](../../src/Erdos1020General/GraphChord.lean).
