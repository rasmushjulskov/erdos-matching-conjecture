# Reviewing the Erdős matching conjecture

This computer-assisted proof has not been independently reviewed. Start with the [paper](notes/chord/FiniteMatching.pdf) and the [proof of the implication](src/Erdos1020General/DyadStatement.lean#L56). We omit the `Erdos1020.` prefix from names in that namespace. `CheckSigns` is a separate namespace.

## The claim

If $k\ge2$, $r\ge1$ and $n\ge kr$, a family of $r$-subsets of an $n$-set with no $k$ disjoint members has size at most

$$
\max\left\{\binom{kr-1}{r},\ \binom nr-\binom{n-k+1}r\right\}.
$$

Take all $r$-sets on $kr-1$ points, or all $r$-sets meeting a fixed set of $k-1$ points. For $k\ge3$ every maximizer is a construction attaining the maximum, up to relabeling. Both types qualify in a tie. For $k=2$ and $n=2r$, choose one set from each complementary pair. For $k=2$ and $n>2r$, every maximizer is a star.

[Jiasheng Yang](https://doi.org/10.5281/zenodo.25443111) claims the bound and all equality cases for $2\le s\le14$, where $s=k-1$ is the largest allowed matching size. This gives $3\le k\le15$ at every rank. For $r\ge3$, compare Yang's two adjacent ground-set sizes with the two layers in step 2 below. We have not verified Yang's proof or calculations.

## Reading order

1. **Check the quantifiers.** Compare [Theorem 1.1](notes/chord/paper/introduction.tex#L8) with [`Paper.matching_bound`](src/Erdos1020General/PaperStatements.lean#L14) and [Appendix B](notes/chord/paper/equality.tex) with [`Rigidity.classified`](src/Erdos1020General/PairAll.lean#L105). The [upstream comparison](notes/chord/upstream/Statement.lean#L77) covers $r\ge3$, $k>0$, $n\ge rk-1$. Inspect $k=1$ and $n=rk-1$ explicitly.

2. **Reduce to two layers.** [Theorem 1.2](notes/chord/paper/introduction.tex#L62) bounds a weighted sum on ranks $r,r-1$ of a $(kr-1)$-set. [`Paper.two_layers`](src/Erdos1020General/PaperStatements.lean#L29) gives the count form. [Proposition 2.5](notes/chord/paper/tower.tex#L94) and [`twinEndBridge`](src/Erdos1020General/TwinEndBridge.lean#L109) turn it into the matching bound. Check that adjoining the distinguished point preserves the forbidden matching condition.

3. **Isolate a counterexample.** Follow the reduction to [`Slice.Obstruction`](src/Erdos1020General/ChordObstruction.lean#L15) and the [exterior gap](notes/chord/paper/exterior.tex#L3) in [`Paper.gap`](src/Erdos1020General/PaperStatements.lean#L142). After trimming to equality, some lower rows may have fractional weight. Check where the proof uses its positive support and where it needs the actual mass.

4. **Read the induction.** [Appendix D](notes/chord/paper/tristep.tex) and [`Dyad.Passed.base`](src/Erdos1020General/DyadExclude.lean#L60) handle three rows by induction on rank. [Proposition E.1](notes/chord/paper/pencil.tex#L8) and [`Slice.Traces.Pencil.below_high`](src/Erdos1020General/PencilComplete.lean#L32) remove the high region. Check the smaller parameters at rank three, where the graph case supplies the start.

<!-- page -->

## Where a mistake would matter most

5. **From a family to numbers.** In [Sections 7–9](notes/chord/paper/moment.tex) and [`Slice.Traces.Moments.realize`](src/Erdos1020General/MomentSetup.lean#L96), a hypothetical obstruction supplies a feasible system of moment inequalities. Trace one diagonal and one off-diagonal entry. Check signs, factors of two, monomial bounds and which layer normalizes each average. Only this direction of the reduction is needed.

6. **From bytes to a contradiction.** Follow the [sign test](notes/chord/paper/verification.tex#L21), [`Dyad.coefficient_ok`](src/Erdos1020General/DyadValues.lean#L100) and [`Dyad.reject_bytes`](src/Erdos1020General/DyadScore.lean#L54). A sum of nonnegative terms would have a strictly negative upper bound. Inspect the error charged for rounding and discarded degrees, especially near zero reciprocal parameters in the [unbounded corner](notes/chord/paper/verification.tex#L155).

7. **From finitely many tests to all integers.** Inspect [`Dyad.cover`](src/Erdos1020General/DyadCoverage.lean#L82) and [`Dyad.Passed.no_loss`](src/Erdos1020General/DyadExclude.lean#L50). Check strip endpoints, the corner and the three-row inventory. The original seven-region claim in Section 10 is separate. The executable covers six regions and five evaluation rules, with $(6383-781)+(488-29)=6061$ keys.

## What must be computed

The kernel proves that [`Dyad.verify`](src/Erdos1020General/DyadRoster.lean#L86) returning `true` implies [`Problem`](src/Erdos1020General/DyadStatement.lean#L36), via [`Dyad.verify_passed`](src/Erdos1020General/DyadExclude.lean#L24) and [`Dyad.Passed.complete`](src/Erdos1020General/DyadTheorem.lean#L11). The same premise gives the equality classification. The [recorded runs](meta/observed-runs.json) returned `true` with both original and compact data. This last result relies on the compiled code, runtime, arithmetic implementation and hardware. A complete kernel proof of the Boolean result remains in progress.

For an independent check, follow [VERIFYING.md](VERIFYING.md) on a clean clone. Inspect [`CheckSigns.direct`](notes/chord/readback/CheckSigns.lean#L74) to see how it constructs one function from distinct keys and calls the theorem's verifier. A successful sample cannot establish the result.

One useful stress test is the [smallest group margin](notes/spectra/chord-groups.txt) on the original data. It occurs in the medium region at $5/288\le x\le7/384$ and $7/192\le y\le11/288$. Recheck that the upper bound remains strictly negative after all error terms. Compact factors can give different margins.

For a discrepancy, record the revision, input hashes, command, transcript and first failing key if available. For a proof issue, identify the first unsupported implication.

The [concordance](THEOREMS.md) lists all 18 numbered results, including the stronger prose claims and separate computations.
