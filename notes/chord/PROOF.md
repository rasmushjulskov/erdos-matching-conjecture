# A finite two-layer approach to the Erdős matching conjecture

> **This page is about v3.0.0 and its earlier versions, not about the current proof.** The recommended proof is v4.0.0. Start with the [README](../../README.md). Use the commands on this page in a clone of the [tag v3.0.0](https://github.com/rasmushjulskov/erdos-matching-conjecture/tree/v3.0.0).

The [paper](FiniteMatching.pdf) presents a computer-assisted proof. No human has refereed it. Start with the [review guide](../../REVIEW.md) or go directly to the [theorem index](../../THEOREMS.md).

## Statement

Here $k$ counts the disjoint sets forbidden and $r$ is their size.
For $k\ge2,\ r\ge1,\ n\ge kr$, the asserted maximum is

$$
 \max\left\{\binom{kr-1}r,\ \binom nr-\binom{n-k+1}r\right\}.
$$

The candidates are all $r$-sets in a fixed $(kr-1)$-set and all $r$-sets
meeting a fixed $(k-1)$-set. For $k\ge3$ the argument also classifies
all maximizers, including ties. At $k=2,n=2r$ one can take one member
of every complementary pair. For $n<kr$ the whole layer is allowed.

## The stronger statement

Set $m=k-1,\ t=r-1,\ N=kr-1$. Consider shifted families $G,H$ on
$[N]$ of ranks $r,t$ with two properties.

1. Every one-point extension of every member of $H$ belongs to $G$.
2. There is no partition into $m$ members of $G$ and one member of $H$.

Write $g,h$ for their densities, $D=\binom{N-m}r/\binom Nr$ and
$E=\binom{N-m}t/\binom Nt$. We prove

$$
 (1-E)g+Dh\le1-E.
$$

This is the two-layer inequality of [López](https://github.com/Javilop/erdos-1020-five-sets)
and the [Open Math Agents](https://github.com/lefttosolve2/open-math-agents)
ladder. The inequality and its implication for matching numbers were
already known as a reduction. We give an argument for the inequality at
all finite parameters. The disjoint averaging, reassignment and exterior-degree
arguments draw on [Iarovikova et al.](https://arxiv.org/abs/2612.23446)
and [Ling](https://arxiv.org/abs/2612.27190).

## How to read the proof

* Section 2 gives the graph base, a shadow bound and the implication
  for arbitrary ground sets. A single interpolation coefficient controls
  every subsequent restriction and link. Appendix B treats equality for arbitrary families.
* Appendix A gives a separate three-row calculation. Two spare slots and three
  rows of length $t$ give fifteen possible score types. Pair indicators
  and a shifted exchange test give a quadratic form. Harmonic projection
  reduces every degree above two to a matrix of size six.
* For $k\ge4,\ r\ge3$, the induction uses only the pairs $(m,r)$,
  $(k,t)$ and $(m,t)$. A hypothetical failure can be trimmed to the
  equality line by reducing $H$, keeping $G$ Boolean.
* Sections 3 and 4 bound the distance from the clique and control the
  first harmonic of a weighted indicator. A nonnegative boundary measure
  comes from pairing the two orientations of a deletion and insertion.
* Sections 5 and 6 show that an obstruction must have positive mass
  outside the first $m$ labels, uniformly in the parameters. The key
  combinatorial step assigns distinct removed labels to disjoint rows
  by testing against one intersecting family per role.
* Sections 7 to 9 record necessary moment inequalities. In the region
  containing the star parameters we also condition on hitting zero, one
  or at least two of the first $m$ labels. Four rows use modified constants.
* Sections 10 and 11 give a contradiction on every region. A witness is a list of
  factors for sums of squares and multipliers for equalities. Their sum
  must be nonnegative for a family. Exact upper bounds on all residual
  coefficients make the sum strictly negative. Reciprocal coordinates
  let a finite number of certificates cover the infinite tails.

## The two routes in Lean

The complete proof has no computational premise. General arguments exclude more than half of the numerical cases, including all of $k=3$, and Lean's kernel checks 2,769 remaining signs. Section 11 and [Appendix G](paper/shortlist.tex) describe it. The statements are in [`proof/Statements.lean`](../../proof/Statements.lean) and the check is in [proof/README.md](../../proof/README.md).

The earlier route of v2.0.0 is kept as a separate check. There [Appendix D](paper/tristep.tex) starts the three-row induction at rank two. The complete proof keeps this induction but excludes the regions by a separate theorem. [Appendix E](paper/pencil.tex) removes the high region at every matching size. The remaining six regions include three subdivisions near the star. [Appendix F](paper/sections.tex) gives a separate estimate in the far region. That route still tests all far entries.

From [`Dyad.verify`](../../src/Erdos1020General/DyadRoster.lean#L86) returning true, [`Dyad.problem`](../../src/Erdos1020General/DyadStatement.lean#L56) gives the conjecture. The equivalence [`Rigidity.classified`](../../src/Erdos1020General/PairAll.lean#L105) includes ties and the complementary pairs at $k=2,n=2r$. Lean names here omit `Erdos1020.`.

The numerical premise of this route is supported by [two earlier direct runs](../../meta/observed-runs.json) over 6,061 entries, which rely on compiled execution. Follow [VERIFYING.md](../../VERIFYING.md) to repeat them and [REPLAY.md](REPLAY.md) for additional arithmetic checks.
