# A finite two-layer approach to the Erdős matching conjecture

**Preprint (peer review pending), 20 December 2026.** The [manuscript](FiniteMatching.pdf)
and [source](paper/main.tex) give the argument. The [initial coverage run](../spectra/chord-full.txt)
established the first complete covering. The programs are
part of this computer-assisted argument. The full proof needs mathematical
review. Several combinatorial and analytic steps have also been checked in Lean.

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
all finite parameters. The disjoint averaging, reassignment and entropy
arguments draw on [Iarovikova et al.](https://arxiv.org/abs/2612.23446)
and [Ling](https://arxiv.org/abs/2612.27190).

## How to read the proof

* Section 2 gives the graph base, a shadow bound and the implication
  for arbitrary ground sets. A single interpolation coefficient controls
  every subsequent restriction and link. Appendix B treats equality.
* Appendix A proves the three-row inequality. Two spare slots and three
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
* Section 10 gives a contradiction on every region. A witness is a list of
  factors for sums of squares and multipliers for equalities. Their sum
  must be nonnegative for a family. Exact upper bounds on all residual
  coefficients make the sum strictly negative. Reciprocal coordinates
  let a finite number of certificates cover the infinite tails.

## Verification

The [reproduction guide](REPLAY.md) explains the generators, the
solver-free checker and the dependencies. The [integer version](exact/run.sh)
also has a standard-library mode. The pinned [second covering](exact/cover.txt)
uses **6,383** strict signs across the four-row step and the general induction
(reduced from an initial 6,416-piece covering by tightening 906 → 873 in the
unmarked varying-$1/(k-1)$ column):

| Induction step | Grid | Varying $1/(k-1)$ | Varying $1/r$ | Both varying | Total |
|---|---:|---:|---:|---:|---:|
| Four rows | 147 | 0 | 266 | 0 | 413 |
| General, outside star region | 1,680 | 873 | 407 | 311 | 3,271 |
| General, star region | 1,260 | 633 | 151 | 655 | 2,699 |
| **Total** | **3,087** | **1,506** | **824** | **966** | **6,383** |

The three split release archives (`witnesses-four.tar.gz`,
`witnesses-bulk.tar.gz`, `witnesses-star.tar.gz`) and their SHA-256 digests are
pinned in [`meta/witness-assets.json`](../../meta/witness-assets.json) and
[`meta/witnesses.sha256`](../../meta/witnesses.sha256).
[Both arithmetic replays](../spectra/chord-replayed.txt) verified all
6,383 signs at the pre-guard baseline (prior to commit `936c2d0` adding the
defensive $k\ge5$ guard in `bounds.py` and `exact/limits.py`); post-guard
re-verification against the exact release checkers runs in
[`.github/workflows/ci-witnesses.yml`](../../.github/workflows/ci-witnesses.yml).
The integer reader certifies a margin of at least
$1{,}033{,}133/10^{15}$ on each piece for its stored normalization.
The counts and rational endpoints are checked independently by the
[Lean coverage proof](../../src/Erdos1020General/CertAtlas.lean).

The [three-row certificate](../slice-exchange/THREE.md) and the elementary
scalar signs are separate from these counts. Search uses numerical
optimization, but a solver's status is never a proof. The two verifiers
share the moment system. The [literal-set audit](audit_exact.py) checks
its nontrivial identities against direct rational averages. For the
three-row base an [incidence test](../slice-exchange/placements3.py)
covers all 41 forms on [twelve actual families](../spectra/chord-placements.txt).
A further
[row comparison](direct/run.py) checks the assembled system, including
the final lower triangles, in [225,095 tests](../spectra/chord-all-rows.txt).

Start with [ChordConclusion](../../src/Erdos1020General/ChordConclusion.lean).
Its single remaining hypothesis, `AnalyticInput`, says that the
[obstruction](../../src/Erdos1020General/ChordObstruction.lean)
described below cannot exist. At three rows this must be shown directly.
At four or more rows one may use the three smaller two-layer estimates.
The [local equivalence](../../src/Erdos1020General/ChordLocal.lean)
and the induction show that the hypothesis is equivalent to the local
inequality together with its upper-layer equality classification for
$k,r\ge3$. Both the ordinary matching bound and its equality cases
follow in Lean under this hypothesis.

An obstruction is a pair on $kr-1$ labels on the equality line with
a missing upper row and an accepted upper row missing all $k-1$ marks.
The lower function can take values in $[0,1]$. Its positive rows must
be eligible, and each strict predecessor must have weight one.
[ChordLine](../../src/Erdos1020General/ChordLine.lean) verifies this
common input form for equality pairs and trimmed violations.

[GraphChord](../../src/Erdos1020General/GraphChord.lean) and
[Selector](../../src/Erdos1020General/Selector.lean) contain unconditional
combinatorial results. [LastShift](../../src/Erdos1020General/LastShift.lean)
and [SelectorBound](../../src/Erdos1020General/SelectorBound.lean) justify
the use of a smaller chord for an unshifted selector. The exact
[count](../../src/Erdos1020General/SelectorCount.lean) and
[average](../../src/Erdos1020General/SelectorAverage.lean) give the missed
mass bound in Section 5 under that smaller chord.
[ChordCut](../../src/Erdos1020General/ChordCut.lean),
[ChordMass](../../src/Erdos1020General/ChordMass.lean) and
[ChordInterior](../../src/Erdos1020General/ChordInterior.lean) check the
trimming step, the density identity, and the strict bounds on the two
densities for a violation. [ChordStep](../../src/Erdos1020General/ChordStep.lean)
proves the ordinary matching bound **assuming** two exclusions of such
violations, at three rows and in the induction from four rows.
[EqualityTransfer](../../src/Erdos1020General/EqualityTransfer.lean) and
[GraphRigidity](../../src/Erdos1020General/GraphRigidity.lean) prove the
graph classification and the implication from equality in the initial
two layers to equality for arbitrary families, including reverse shifts
and ties. [ThreeRigidity](../../src/Erdos1020General/ThreeRigidity.lean)
also checks that the four allowed score patterns at equality suffice
to classify the three-row deletion.

[ChordNested](../../src/Erdos1020General/ChordNested.lean) checks the
mixed-layer norm bounds. [ChordBand](../../src/Erdos1020General/ChordBand.lean)
and [ChordProjection](../../src/Erdos1020General/ChordProjection.lean)
remove the constant and linear components. The
[four spectral matrices](../../src/Erdos1020General/ChordMatrix.lean)
are checked for arbitrary lists of features and for
[conditional randomness](../../src/Erdos1020General/ChordJoint.lean).
[ChordUpper](../../src/Erdos1020General/ChordUpper.lean) and
[ChordExtend](../../src/Erdos1020General/ChordExtend.lean) prove the
pointwise and conditional estimates of Section 4 under the smaller
chord, including the boundary signs. [ChordContraction](../../src/Erdos1020General/ChordContraction.lean)
checks the general contraction in Section 7 for arbitrary label weights.
[ChordFirstIdentity](../../src/Erdos1020General/ChordFirstIdentity.lean)
deduces the first projection identity and the sign of its boundary term.
[ChordSandwich](../../src/Erdos1020General/ChordSandwich.lean)
and [ChordClique](../../src/Erdos1020General/ChordClique.lean) check
the variance, mixed term and density test at the clique, including
four rows. [CertWindow](../../src/Erdos1020General/CertWindow.lean) combines
them with the moment ranges.
[CliqueGap](../../src/Erdos1020General/CliqueGap.lean) checks the scalar
inequalities using finite binomial sums and proves $h>33/125$ and
$e<151/250$ under the smaller chord. The region bounds then require
only the lower bounds on the first projection and on exterior mass.
[CertConclusion](../../src/Erdos1020General/CertConclusion.lean) checks
the general implication of the coefficient sign test, and
[CertRegions](../../src/Erdos1020General/CertRegions.lean) checks the
partition of the moment ranges and uses all 6,383 domains. The general
moment construction, scalar bounds, three-row harmonic certificate
and individual signs still require verification outside Lean.
