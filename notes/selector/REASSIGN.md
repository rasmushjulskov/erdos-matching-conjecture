# Assigning deleted labels without enlarging the ground set

This gives a finite replacement for the reassignment of positive labels in
[Iarovikova et al., Appendix E.2](https://arxiv.org/abs/2612.23446).
It addresses the fixed-population obstruction
for that reassignment. The resulting probabilities are hypergeometric.
It does not prove that the later product-space inequalities survive.
The [Lean module](../../src/Erdos1020General/Selector.lean) checks the
assignment, insertion and matching implications.

## 1. An intersecting family per role

Take $s$ roles, with allowed rows $A_i$ for role $i$. They are
cross-dependent if no choice of one row per role is pairwise disjoint.
For each role choose any intersecting family $B_i$. Put
$$
 E=\bigcap_{i=1}^s A_i\ \cup\ \bigcup_{i=1}^s(A_i\cap B_i).
$$
If the input is cross-dependent, $E$ has matching number less than $s$.
In a putative matching, give each row outside the intersection a role
witnessing its membership in the union. Two rows cannot use the same
role by the intersecting property. Assign the unused roles to the
remaining rows in any order. This argument works for arbitrary
$A_i$, including ones that are not nested.

Suppose the ground set has $st$ labels, one distinguished label $v$,
and all rows have size $t\ge2$. Identify each family with a pair of
ordinary layers of ranks $t,t-1$ according to absence or presence of $v$.
Suppose replacing $v$ by any missing ordinary point preserves every $A_i$
and $B_i$. It then preserves $E$. Use
$$
 b(s,t)=\frac{D}{1-D/(t-1)},\qquad
 D=\binom{s(t-1)}t\big/\binom{st-1}t .
$$
For a family $A$ let $\mu_b(A)$ choose the lower layer with probability
$b$ and sample uniformly within the chosen layer. The two-layer inequality
LS$(s,t)$ states that $\mu_b(E)\le1-b$ when $E$ is shifted and avoids
an $s$-matching. This is equivalent to the [usual normalization](../slice-exchange/THREE.md)
since the lower star misses a fraction $tD/(t-1)$.

In applying LS one can shift $E$ on the ordinary labels first. An
ordinary compression preserves both layer counts and the absence of an
$s$-matching. It also preserves insertion. Indeed on a two-element orbit
the left membership is replaced by the maximum and the right membership
by the minimum. The extension implication holds on each orbit since a
point outside the two shifted positions can be added simultaneously.
When inserting one of the two positions, either the source or the target
is fixed and both original implications hold. Thus no shift involving
$v$ is needed.

## 2. Hypergeometric weights

Choose distinct ordinary labels $z_1,\ldots,z_s$ uniformly without
replacement and take $B_i=\{Y:z_i\in Y\}$. This needs only $st-1\ge s$.
For a row with $j$ ordinary points let $d$ be the number of failed
roles. Its probability of falling outside $E$ is
$$
 R_j(d)=\mathbf1_{d>0}\,
 \frac{\binom{st-1-j}{s-d}}{\binom{st-1}{s-d}} .
$$
This follows by avoiding the selectors of all the successful roles.
In particular it also holds with nested roles, when only selectors
for the first $s-1$ are needed. Averaging the conclusion of §1 gives
$$
 (1-b)\mathbb E_t R_t(d)+b\mathbb E_{t-1}R_{t-1}(d)\ge b. \tag{1}
$$
This only assumes LS$(s,t)$ and the cross-dependence and insertion
hypotheses above. If all $A_i$ are the same clique avoiding $v$, or
all are the same star hitting $s-1$ ordinary centres, equality holds.
For fixed $s$ as $t\to\infty$, both weights converge to
$\mathbf1_{d>0}(1-1/s)^{s-d}$, the fresh-label expression.

## 3. Application after one exterior row

Let $r=t+1$, $k=s+1$, and $F$ be shifted on $kr$ labels with no
$k$-matching. Let $v$ be the last label. Mark any $s$ ordinary labels
$C$ and write $P$ for the remaining $kt$ ordinary labels. For
$X\in F$ disjoint from $C$ and avoiding $v$, there are exactly $st$
points left off $C\cup X$, including $v$. On this remainder let
$A_i$ consist of the $t$-sets that enter $F$ on adding the $i$-th mark.
They are cross-dependent by adjoining $X$ and have insertion by shifting.
The function $d$ in (1) is computed directly on the unmarked row.

If $X\in F$ avoids $C$ but contains $v$, replace $v$ by a uniformly
chosen ordinary point outside $X\cup C$ and apply (1). Averaging over
that point leaves the tested ordinary part uniform on its required
layer off $X\cup C$. Thus the following inequality holds on **both**
exterior layers. Put $L=X\setminus\{v\}$. For $Y\subseteq P$ of size
$t$ write $d_0(Y)=\#\{i:Y+i\notin F\}$, summing over marks. For
$|Y|=t-1$ use $d_1(Y)=\#\{i:Y+i+v\notin F\}$. Then
$$
 (1-b)\mathbb E_{Y\in\binom{P\setminus L}{t}} R_t(d_0(Y))
  + b\mathbb E_{Y\in\binom{P\setminus L}{t-1}}R_{t-1}(d_1(Y))\ge b.
 \tag{2}
$$
When the marks are the first $s$ labels, $R_t(d_0)$ vanishes on all
ordinary $t$-subsets of an accepted exterior upper row. Likewise
$R_{t-1}(d_1)$ vanishes on all $(t-1)$-subsets of the ordinary part of
an accepted exterior lower row. Both statements follow by replacing
one label by any mark.

## 4. A possible rank induction

Instead delete **$k$** ordinary labels $C$ without fixing an exterior
row. Use each deleted label as one role and let $A_i$ consist of the
$(r-1)$-sets $Y$ off $C$ with $Y+i\in F$. For any choice of ordinary
selectors the resulting family $E$ satisfies the hypotheses of
LS$(k,r-1)$ after shifting. If $C$ is in increasing order and the
selectors are individual points, the test for membership in $E$ is
simply to append the first deleted label whose selector belongs to $Y$,
or the last deleted label if there is none. Thus a test of the lower
rank bound is a linear inequality in the indicator of $F$.

The open issue is whether, for every shifted $F$ with score above its
rank-$r$ bound, **some** such projection exceeds its rank-$(r-1)$
bound. A proof for all $k,r$ would imply LS by induction from the graph
case. The tests in the accompanying card are finite evidence only.
