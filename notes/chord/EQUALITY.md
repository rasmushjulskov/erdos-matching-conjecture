# Equality in the matching bound

Here is the extra conclusion of a **sharp** two-layer theorem. Assume
LS$(k,r)$ with only the upper clique and the two star layers attaining
equality on shifted pairs. We use $k\ge 3$, $r\ge 2$, $n\ge kr$.
Then every largest matching-free family is a complete $r$-graph on
$kr-1$ points or the family of all $r$-sets meeting a fixed $(k-1)$-set,
according to which has the larger size. At a tie either construction
is possible. All statements allow a permutation of the points.

## Equality along the tower

First shift the family. Take $q=kr-1$, $m=k-1$ and the coefficient $p$
chosen in [TOWER](TOWER.md). Equality at $n$ forces equality in the
upper bound at every step
$$
 |G_{i+1}|=|G_i|+|H_i|\le (1-p)\binom qr+p S(i+1,r).
$$
Indeed, the next deficit is the current deficit plus the nonnegative
link deficit. At $q$ we therefore have equality in both estimates
(3), and hence in LS. For the upper clique this forces $p=0$, so no
edge was added. For the star this gives $p=1$.

In the latter case the link at $q+1$ is the entire lower star on
$[q]$. Given the lower star at stage $i$, the part of the next link
avoiding $i+1$ is a subfamily of it by shifting. The part containing
$i+1$ also has to hit the first $m$ labels. Otherwise one could replace
$i+1$ by an unused point in $[i]$ outside the marks and obtain an
edge in the deletion avoiding the marks. There are enough points since
$i-m\ge r$. The next link is thus a subfamily of the lower star
and has its full size by equality. This proves the assertion by induction.

## Undoing a shift

A shift replacing $j$ by $i$ sorts each pair of edges of the form
$T+i,T+j$ independently, for $T$ of size $r-1$ avoiding $i,j$.
Only pairs having just one accepted edge can differ before and after.
All edges containing both or neither stay fixed.

Suppose the result is the clique on $A$. Unless $i\in A,j\notin A$,
no unsorted pair could have changed. In that case the ambiguous
pairs are precisely those indexed by $T\in\binom{A-\{i\}}{r-1}$.
Colour each $T$ by the choice of $i$ or $j$ before the shift.
Disjoint tails cannot have different colours. The corresponding two
disjoint edges could be completed by partitioning the remaining
$(k-2)r$ points in $A-\{i\}$ into $k-2$ clique edges.

Suppose the result is the star with centres $C$. The only ambiguous
case is $i\in C,j\notin C$. Here use all tails on
$[n]\setminus(C\cup\{j\})$. Again disjoint tails of different colours
would give a forbidden matching. The $k-2$ other centres can each be
completed with $r-1$ unused points, since
$n-k-2(r-1)\ge (k-2)(r-1)$. All edges meeting any such centre are
unchanged by the shift.

In both arguments the tail ground set has more than $2(r-1)$ points.
The graph on its $(r-1)$-sets joining disjoint pairs is connected.
Two sets differing by one element have a common disjoint neighbour,
and one-element replacements connect all the sets. Thus the colour
is constant. The preimage is the same construction, possibly with
$i,j$ transposed. Reverse the entire sequence of shifts.

## Exceptional parameters

For $k=2$ and $n=2r$ one must choose precisely one set from each
complementary pair, in any way. At $n>2r$ only stars are possible.
Here is a short proof of that last assertion using the bound alone.
The star size $\binom{n-1}{r-1}$ exceeds the clique size. In a shifted
intersecting family the deletion at $n$ is intersecting, as is the link.
For the link, disjoint tails would allow replacing $n$ in one edge by
a point outside both tails. At equality the two sizes have to reach
$\binom{n-2}{r-1}$ and $\binom{n-2}{r-2}$ by Pascal's identity.
By induction on $r$ the link is a star since $n-1>2(r-1)$.
Insertion then forces the deletion to contain the star at the same
centre, filling its entire size. The reverse-shift proof for stars
still works since $n-2>2(r-1)$.

For $r=1$ any $\min(n,k-1)$ distinct singletons are optimal. If
$n<kr$ the entire layer is the unique largest family.
