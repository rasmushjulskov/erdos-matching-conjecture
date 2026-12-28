# Reviewing the Erdős matching conjecture

> **This page is about v3.0.0 and its earlier versions, not about the current proof.** The recommended proof is v4.0.0. Start with the [README](README.md). Use the commands on this page in a clone of the [tag v3.0.0](https://github.com/rasmushjulskov/erdos-matching-conjecture/tree/v3.0.0).

The Lean kernel checks the complete proof [without a hypothesis](proof/Statements.lean). It is computer-assisted, and no human has refereed it. Read those statements first, then the [paper](notes/chord/FiniteMatching.pdf) for the argument. We omit the `Erdos1020.` prefix from names in that namespace.

## The claim

If $k\ge2$, $r\ge1$ and $n\ge kr$, a family of $r$-subsets of an $n$-set with no $k$ disjoint members has size at most

$$
\max\left\{\binom{kr-1}{r},\ \binom nr-\binom{n-k+1}r\right\}.
$$

Take all $r$-sets on $kr-1$ points, or all $r$-sets meeting a fixed set of $k-1$ points. For $k\ge3$ every maximizer is a construction attaining the maximum, up to relabeling. Both types qualify in a tie. For $k=2$ and $n=2r$, choose one set from each complementary pair. For $k=2$ and $n>2r$, every maximizer is a star.

[Jiasheng Yang](https://doi.org/10.5281/zenodo.25443111) claims the bound and all equality cases for $2\le s\le14$, where $s=k-1$ is the largest allowed matching size. This gives $3\le k\le15$ at every rank. For $r\ge3$, compare Yang's two adjacent ground-set sizes with the two layers in step 2 below. We have not verified Yang's proof or calculations.

## Reading order

1. **Check the statements.** Compare [Theorem 1.1](notes/chord/paper/introduction.tex#L8) with [`Proved.problem`](proof/Statements.lean#L12), [`Proved.sizes`](proof/Statements.lean#L17) and [`Proved.maximizers`](proof/Statements.lean#L21). Read the definitions they use: [`f`, `emcBound` and `EMCStatement`](src/Erdos1020General/Definitions.lean), [`Family`](src/Erdos1020General/TwinShift.lean#L13) and [`Rigidity.Winners`](src/Erdos1020General/PairAll.lean#L51). The last one uses [`layer`](src/Erdos1020General/TwinSections.lean#L11), [`Two.Transversal`](src/Erdos1020General/PairTight.lean#L8), [`IsStar`](src/Erdos1020General/SliceStars.lean#L17), [`starSize`](src/Erdos1020General/SliceStars.lean#L10) and [`Clique`](src/Erdos1020General/ChordEquality.lean#L11). Inspect $k=1$ and $n=rk-1$ explicitly.

2. **Reduce to two layers.** [Theorem 1.2](notes/chord/paper/introduction.tex#L62) bounds a weighted sum on ranks $r,r-1$ of a $(kr-1)$-set. [Proposition 2.5](notes/chord/paper/tower.tex#L95) and [`twinEndBridge`](src/Erdos1020General/TwinEndBridge.lean#L109) turn it into the matching bound. Check that adjoining the distinguished point preserves the forbidden matching condition.

3. **Isolate a counterexample.** Follow the reduction to [`Slice.Obstruction`](src/Erdos1020General/ChordObstruction.lean#L15) and the [exterior gap](notes/chord/paper/exterior.tex#L3) in [`Paper.gap`](src/Erdos1020General/PaperStatements.lean#L142). After trimming to equality, some lower rows may have fractional weight. Check where the proof uses its positive support and where it needs the actual mass.

4. **Read the induction.** [`Slice.AnalyticInput`](src/Erdos1020General/ChordConclusion.lean#L15) is the whole induction step: no obstruction at $(k,r)$, given the inequality at the smaller parameters. [`Tri.excludes_three`](proof/src/Erdos1020General/TriJoin.lean#L194) excludes every region at $k=3$. Check the smaller parameters at rank three, where the graph case supplies the start.

<!-- page -->

## Where a mistake would matter most

5. **From a family to numbers.** In [Sections 7–9](notes/chord/paper/moment.tex) and [`Slice.Traces.Moments.realize`](src/Erdos1020General/MomentSetup.lean#L96), a hypothetical obstruction supplies a feasible system of moment inequalities. Trace one diagonal and one off-diagonal entry. Check signs, factors of two, monomial bounds and which layer normalizes each average. Only this direction of the reduction is needed.

6. **Ranges excluded in general.** [Proposition 11.2](notes/chord/paper/kernel.tex#L48) removes the high region by [Proposition E.1](notes/chord/paper/pencil.tex#L8) and large ranges of the other six regions. The paper proves the high and far rows of its table. For the other rows [Appendix G](notes/chord/paper/shortlist.tex) gives outlines, and the proof is the Lean source. The [concordance](THEOREMS.md) links every row to its theorem.

7. **The remaining 2,769 signs.** In each, a sum of nonnegative terms would have a strictly negative upper bound. Follow the [sign test](notes/chord/paper/verification.tex#L25). Inspect the error charged for rounding and discarded degrees, especially near zero reciprocal parameters in the [unbounded corner](notes/chord/paper/verification.tex#L159). The final join requires a sign at every position left in a closed list. [`Stamp.Dispatch.StampClosing.pending_count`](proof/src/Erdos1020General/StampClosing.lean#L47) proves that none is missing.

## What the checks establish

The [full check](proof/README.md) compiles all 11,179 modules from source and replays each with Lean's kernel. The results use only `propext`, `Classical.choice` and `Quot.sound`, and the check proves the [pinned public statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/1020.lean). A second kernel, NanoDa, has checked the theorem behind `Proved.problem`, the value for $r\ge3$. It has not checked ranks 1 and 2, the classification or the comparison with the public statement. One still has to trust the kernel, the compiled Mathlib files, the machine and the [wording of the statements](proof/README.md#what-remains-to-be-trusted).

An [earlier check](VERIFYING.md) from v2.0.0 uses other data. There the kernel proves that [`Dyad.verify`](src/Erdos1020General/DyadRoster.lean#L86) returning `true` implies the result, and a compiled program evaluates it on 6,061 entries. The complete proof does not depend on it.

For a discrepancy, record the revision, command, module or key, and transcript. For a proof issue, identify the first unsupported implication. The concordance lists all 22 numbered results and says which claims are argued only in prose.
