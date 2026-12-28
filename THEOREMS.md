# Paper and Lean concordance

> **This page is about v3.0.0 and its earlier versions, not about the current proof.** The recommended proof is v4.0.0. Start with the [README](README.md). Use the commands on this page in a clone of the [tag v3.0.0](https://github.com/rasmushjulskov/erdos-matching-conjecture/tree/v3.0.0).

This index covers the 22 numbered results in the [manuscript](notes/chord/FiniteMatching.pdf). Each heading links to its statement. We omit the `Erdos1020.` prefix from names in that namespace. `FC9097` is a separate namespace. Links go to declarations, so the hypotheses are visible in context. The [axiom report](notes/spectra/chord-axioms.txt) records the names checked in the project environment. It says nothing about the truth of a theorem's premises.

**Conditional** means that the proof needs `Dyad.verify w = true` for a function
`w : Domains.Region → Dyad.Spot → ByteArray`. **Kernel** means that Lean proves the indicated implication with the local mathematical hypotheses listed in the paper. These include smaller induction cases where stated. **Variant** identifies a change of formulation or scope. **Prose** and **external calculation** identify claims for which this distribution gives no matching Lean theorem.

**Two routes.** The complete proof has no such premise. Its results are 1.1, 11.1 and 11.2 below, and [proof/README.md](proof/README.md) describes its check. **Conditional** marks the theorems of the earlier route from v2.0.0. Both routes use the kernel lemmas listed here, except where an entry names one of them.

## The conclusions

### [1.1 • Matching bound and equality](notes/chord/paper/introduction.tex#L8)
<!-- thm:matching -->

**Kernel.** [`Proved.sizes`](proof/Statements.lean#L17) gives the maximum for $k\ge1$, $r\ge1$ and $n\ge rk-1$, and [`Proved.maximizers`](proof/Statements.lean#L21) gives all maximizers for $k\ge2$, $r\ge1$ and every $n$, with ties and boundary cases. For $n<kr$ the maximizer is the whole layer, which also gives the size there. Neither has a premise. [`Proved.problem`](proof/Statements.lean#L12) is the public formulation.

**Conditional.** The theorems of the earlier route are these. [`Paper.matching_bound`](src/Erdos1020General/PaperStatements.lean#L14) is the upper bound for an individual uniform family. [`Dyad.sizes`](src/Erdos1020General/DyadTheorem.lean#L32) gives the maximum for every $n$ when $k\ge2$ and $r\ge1$. [`Dyad.equality`](src/Erdos1020General/DyadTheorem.lean#L37) gives necessity for $k\ge3$ and $n\ge kr$. The converse, ties and all the smaller boundary cases are in [`Rigidity.classified`](src/Erdos1020General/PairAll.lean#L105), an equivalence with [`Rigidity.Winners`](src/Erdos1020General/PairAll.lean#L51). Appendix B concerns arbitrary families after undoing shifts.

The maximizers in both routes are as follows.

- For $n<kr$ the only maximizer is the entire layer.
- For $k=2$ and $n=2r$ one takes exactly one member of each complementary pair. For $n>2r$ only stars occur.
- For $k\ge3$ and $n\ge kr$, a clique on $kr-1$ points or the family meeting $k-1$ fixed points must attain the maximum. Equal values allow both constructions.
- The separate $k=1$ case is unconditional by [`one_free`](src/Erdos1020General/DyadStatement.lean#L8) and [`single_size`](src/Erdos1020General/DyadStatement.lean#L20).

The pinned public conjecture asks for $r\ge3$, $k>0$ and $n\ge rk-1$. See [`Problem`](src/Erdos1020General/DyadStatement.lean#L36), [`Dyad.problem`](src/Erdos1020General/DyadStatement.lean#L56) and [`FC9097.problem_eq`](notes/chord/upstream/Statement.lean#L77). The last comparison is a separate build, discussed in [VERIFYING.md](VERIFYING.md).

### [1.2 • Two layers](notes/chord/paper/introduction.tex#L62)
<!-- thm:ls -->

**Conditional.** [`Paper.two_layers`](src/Erdos1020General/PaperStatements.lean#L29) uses the integer count form displayed just after the theorem. Membership in [`Twin.eligible`](src/Erdos1020General/TwinSections.lean#L22) imposes the lower rank, insertion and forbidden partition tests. The bound even permits an unshifted lower subfamily. [`Paper.two_layers_equal`](src/Erdos1020General/PaperStatements.lean#L61) assumes both families are shifted and $k\ge3$. It identifies both layers at equality, including $r=2$. See [`ls_iff_pairs`](src/Erdos1020General/TwinSections.lean#L45) and [`Slice.balance_iff`](src/Erdos1020General/ChordLine.lean#L50) for changes of normalization. Lean labels start at zero.

The complete proof has no separate closed theorem for 1.2. [`Stamp.Dispatch.StampLow65.input_from_rest`](proof/src/Erdos1020General/StampLow65Final.lean#L57) gives [`Slice.AnalyticInput`](src/Erdos1020General/ChordConclusion.lean#L15) from the remaining signs, and the theorems in [`StampTheorem`](proof/src/Erdos1020General/StampTheorem.lean) apply it with none outstanding. [`Slice.AnalyticInput.chord`](src/Erdos1020General/ChordConclusion.lean#L34) derives the inequality from it for all $k,r\ge2$. For $k,r\ge3$, [`Slice.AnalyticInput.sharp`](src/Erdos1020General/ChordConclusion.lean#L37) shows that equality forces the upper family to be the full layer or a star.

## From the local inequality to all ground sets

### [2.1 • Graphs](notes/chord/paper/tower.tex#L7)
<!-- lem:graph -->

**Kernel.** [`ls_graph`](src/Erdos1020General/GraphChord.lean#L167) proves the rank-two inequality. [`Rigidity.graph_tight`](src/Erdos1020General/GraphRigidity.lean#L25) supplies the equality step for the upper family, used with the count identity for the lower family.

### [2.2 • Shadow bound](notes/chord/paper/tower.tex#L36)
<!-- lem:shadow -->

**Prose.** The real-parameter shadow theorem and the derivative argument that follows it are given on paper. Lean proves the integer chord directly in [`Twin.shadow_chord`](src/Erdos1020General/TwinChord.lean#L49) and [`Twin.link_chord`](src/Erdos1020General/TwinChord.lean#L68). No real-binomial interpolation theorem is assumed by the formal proof.

### [2.3 • Propagation to the next layer](notes/chord/paper/tower.tex#L57)
<!-- lem:prop -->

**Kernel.** [`Paper.propagate`](src/Erdos1020General/PaperStatements.lean#L108) takes a real fraction $p\in[0,1]$ and writes $j=d+1$. It applies the integer inequality at the actual ratio, treating zero star size separately.

### [2.4 • Link mass](notes/chord/paper/tower.tex#L78)
<!-- cor:linkmass -->

**Variant.** [`ChordCut.to_star`](src/Erdos1020General/ChordMass.lean#L18) and [`ChordCut.lower_bound`](src/Erdos1020General/ChordMass.lean#L33) give the two cardinality comparisons, the latter under $\mathrm{LS}(k,r)$. [`Slice.OnLine.at_star`](src/Erdos1020General/ChordLocal.lean#L23) gives the upper-layer lower bound on the equality line. For fractional weights use [`Slice.Pair.total_dom`](src/Erdos1020General/ChordLocal.lean#L18) to bound total mass by the support size. The paper combines and normalizes these statements.

### [2.5 • Reduction to two layers](notes/chord/paper/tower.tex#L95)
<!-- prop:tower -->

**Kernel.** [`twinEndBridge`](src/Erdos1020General/TwinEndBridge.lean#L109) assumes $\mathrm{LS}(k,r)$ at this same pair and returns `EMCStatement r k`, including $n=kr-1$. Rank one also follows directly from [`emc_rank_one`](src/Erdos1020General/TwinEndBridge.lean#L134).

## The moment inequalities

### [3.1 • Sampling multipliers](notes/chord/paper/harmonic.tex#L9)
<!-- lem:spectra -->

**Variant.** The paper states the normalized disjoint and nested multipliers simultaneously in all degrees. The formal proof uses finite-layer identities and the squared bounds [`Slice.cross_bound`](src/Erdos1020General/ChordNested.lean#L30) and [`Slice.nested_bound`](src/Erdos1020General/ChordNested.lean#L59). The full signed multiplier formulation is a prose statement here.

### [4.1 • Weights](notes/chord/paper/restrictions.tex#L31)
<!-- lem:weights -->

**Variant.** The simultaneous monotonicity, limits and logarithmic estimates are argued in prose. The finite inequalities actually used in the formal reduction have direct proofs, including [`Slice.Weights.delta`](src/Erdos1020General/WeightGap.lean#L61) and [`Slice.Weights.delta_cap`](src/Erdos1020General/WeightSharp.lean#L10). The scope of these estimates is set by their integer hypotheses.

### [4.2 • Conditioning off a row](notes/chord/paper/restrictions.tex#L91)
<!-- lem:off -->

**Variant.** [`Slice.Pair.off_upper`](src/Erdos1020General/ChordUpper.lean#L34), [`Slice.Pair.off_lower`](src/Erdos1020General/ChordOutside.lean#L73) and [`Slice.Pair.lower_localizes`](src/Erdos1020General/ChordExtend.lean#L49) express the off-row tests with the preceding matching-size premise. [`Slice.OnLine.edge`](src/Erdos1020General/ChordEquations.lean#L64) proves the lower limit on $e$. The display using $U,J$ in the paper rewrites these tests in normalized coordinates.

### [4.3 • Distance from the clique](notes/chord/paper/restrictions.tex#L140)
<!-- lem:clique -->

**Variant.** [`Slice.Obstruction.clique_gap`](src/Erdos1020General/CliqueGap.lean#L69) proves $h>33/125=0.264$ and $e<151/250=0.604$ for an obstruction. The stronger lower bound $h>1-2/\exp(1)$ uses a prose argument and an [external Bernstein coefficient check](notes/selector/clique.py). The rational bounds suffice for the verifier.

### [4.4 • First projection and strips](notes/chord/paper/restrictions.tex#L242)
<!-- lem:first -->

**Variant.** [`Slice.Obstruction.coarse`](src/Erdos1020General/FirstCoarse.lean#L87) proves $b^2v\ge(3/400)x+(11/100)e$, and [`Slice.Obstruction.strip`](src/Erdos1020General/FirstStrips.lean#L42) gives $v>1/1000$ in the indicated strips. The Lean hypotheses for 4.3–4.5 require a missing upper row and a selected exterior upper row. The paper discusses trimmed pairs more generally. The formal argument uses only the obstruction case.

### [4.5 • Corner](notes/chord/paper/restrictions.tex#L262)
<!-- lem:tail -->

**Variant.** [`Slice.Obstruction.corner`](src/Erdos1020General/TailClose.lean#L56) proves $v>1/16$ for an obstruction at $m=k-1\ge24$ and $r\ge24$. Here and in 4.4 the smaller matching-size inequality is an input.

### [5.1 • Selection and the exterior operator](notes/chord/paper/selector.tex#L87)
<!-- lem:selectop -->

**Variant.** [`Slice.Traces.selector`](src/Erdos1020General/TraceExclusion.lean#L68) and [`Slice.Traces.Frame.selected`](src/Erdos1020General/TraceSelected.lean#L60) implement selection on the positive support. [`Slice.TwoLayer.Size.operator`](src/Erdos1020General/LayerBound.lean#L51) is the squared variance estimate for the scaled operator. [`Slice.Traces.Frame.swing`](src/Erdos1020General/TraceSwing.lean#L61) combines the estimates. The paper states a separate vanishing identity for the deletion term. The Lean application uses its nonnegativity in [`Slice.Traces.pull_test`](src/Erdos1020General/TraceSwing.lean#L51) and does not require that stronger identity.

### [6.1 • Exterior gap](notes/chord/paper/exterior.tex#L3)
<!-- lem:gap -->

**Kernel.** [`Paper.gap`](src/Erdos1020General/PaperStatements.lean#L142) proves all three strict inequalities for the non-star case on the trimmed line with $g<1$, $m\ge4$, $r\ge3$ and [`Slice.Smaller`](src/Erdos1020General/ChordConclusion.lean#L12). This last condition supplies the three smaller two-layer inequalities. [`Slice.Traces.exterior_floors`](src/Erdos1020General/TraceComplete.lean#L35) also treats the separate four-row constants.

## Certificates and appendices

### [10.1 • Original seven-region certificate claim](notes/chord/paper/verification.tex#L7)
<!-- cert:full -->

**External calculation.** This statement concerns every original region for $k\ge4$, including the high region. The [original cover](notes/chord/exact/cover.txt) has 6,383 entries. [`Domains.plan_valid`](src/Erdos1020General/CertAtlas.lean#L26), [`Domains.complete`](src/Erdos1020General/CertAtlas.lean#L36) and [`Slice.Certificate.exclude`](src/Erdos1020General/CertConclusion.lean#L48) check coverage and the general sign implication. There is no Lean theorem here asserting the existence of all the original certificates.

The compiled check of v2.0.0 takes a different route through Sections 7–10 and Appendices D and E. [`Slice.Traces.Moments.realize`](src/Erdos1020General/MomentSetup.lean#L96) associates the moment data to an obstruction. [`Dyad.cover`](src/Erdos1020General/DyadCoverage.lean#L82) and [`Dyad.input_law`](src/Erdos1020General/DyadSpots.lean#L30) handle coverage and parameter enclosures. [`Dyad.coefficient_ok`](src/Erdos1020General/DyadValues.lean#L100) and [`Dyad.reject_bytes`](src/Erdos1020General/DyadScore.lean#L54) connect the integer test to the exclusion. [`Dyad.verify_passed`](src/Erdos1020General/DyadExclude.lean#L24) and [`Dyad.Passed.complete`](src/Erdos1020General/DyadTheorem.lean#L11) yield [`Slice.AnalyticInput`](src/Erdos1020General/ChordConclusion.lean#L15). The only nonlocal premise in [`Dyad.problem`](src/Erdos1020General/DyadStatement.lean#L56) is the Boolean result. The [recorded executions](meta/observed-runs.json) evaluate it on 6,061 entries. The [complete proof](proof/README.md) does not use that result. It supplies [`Slice.AnalyticInput`](src/Erdos1020General/ChordConclusion.lean#L15) from 2,769 signs checked by the kernel.

### [11.1 • The bound without a numerical premise](notes/chord/paper/kernel.tex#L12)
<!-- thm:kernel -->

**Kernel.** [`Proved.problem`](proof/Statements.lean#L12), [`Proved.sizes`](proof/Statements.lean#L17) and [`Proved.maximizers`](proof/Statements.lean#L21). None has a hypothesis beyond the ranges of the variables and, for the classification, that the family consists of $r$-sets. See [proof/README.md](proof/README.md) for the complete check.

### [11.2 • Ranges excluded without a separate sign](notes/chord/paper/kernel.tex#L48)
<!-- prop:exclusions -->

**Kernel.** The paper proves the high and far rows and gives outlines for the others. The modules for the high and far rows are in `src/Erdos1020General`. The others are in `proof/src/Erdos1020General`.

| Region | Lean theorem | Module |
| --- | --- | --- |
| all, $m=2$ | [`Tri.excludes_three`](proof/src/Erdos1020General/TriJoin.lean#L194) | `TriJoin` |
| high | [`Slice.Traces.Pencil.below_high`](src/Erdos1020General/PencilComplete.lean#L32) | `PencilComplete` |
| far | [`Slice.Ordered.Sections.far_reviewed`](src/Erdos1020General/SectionReviewed.lean#L44), [`Slice.Ordered.Sections.far_large`](src/Erdos1020General/SectionInfinity.lean#L31) | `SectionReviewed`, `SectionInfinity` |
| low, $m\ge96$ | [`Stamp.Trim.rank_proved`](proof/src/Erdos1020General/StampLow.lean#L9), from [`Slice.Traces.Low.proved`](proof/src/Erdos1020General/RankEnd.lean#L11) and [`Slice.Traces.Outer.proved`](proof/src/Erdos1020General/OuterClosed.lean#L36) | `StampLow`, `RankEnd`, `OuterClosed` |
| low, $3\le m\le23$, and $24\le m\le98$ with $r\le23$ | [`LowLine.LowLineFourDone.empty`](proof/src/Erdos1020General/LowLineFourDone.lean#L15) collects the certificates `LowLine.Y3` to `Y23` and `X3` to `X23` | `LowLineFourDone` |
| middle | [`Slice.LinkPrice.proved`](proof/src/Erdos1020General/LinkPriceMiddle.lean#L10) | `LinkPriceMiddle` |
| small | [`Slice.Traces.Outer.Test.From48.small_empty`](proof/src/Erdos1020General/Outer48Closed.lean#L45), [`From33.small_empty`](proof/src/Erdos1020General/Outer33Closed.lean#L39) | `Outer48Closed`, `Outer33Closed` |
| medium | [`Stamp.Trim.mid_low_proved`](proof/src/Erdos1020General/StampMidLow.lean#L17) | `StampMidLow` |
| large | [`Stamp.Trim.large_excluded`](proof/src/Erdos1020General/StampPeakClosed.lean#L19), from [`Slice.Traces.Peak.proved`](proof/src/Erdos1020General/PeakProof.lean#L16) and [`Slice.Traces.Outer.proved`](proof/src/Erdos1020General/OuterClosed.lean#L36) | `StampPeakClosed`, `PeakProof`, `OuterClosed` |

### [E.1 • Upper bound on the first projection](notes/chord/paper/pencil.tex#L8)
<!-- prop:pencil -->

**Kernel.** [`Slice.Traces.Pencil.below_high`](src/Erdos1020General/PencilComplete.lean#L32) proves $v<(11/10)v_*$ from the frame, the trimmed line and the preceding matching-size inequality. This removes 781 high entries at $k\ge4$ and 29 at $k=3$ from the compiled check of v2.0.0. The complete proof uses the same theorem.

### [F.1 • Far region](notes/chord/paper/sections.tex#L15)
<!-- prop:farshort -->

**Kernel.** [`Paper.far_short`](src/Erdos1020General/PaperStatements.lean#L163) assumes $\mathrm{LS}(m,r)$ and combines the ranges of [`Slice.Ordered.Sections.far_reviewed`](src/Erdos1020General/SectionReviewed.lean#L44) and [`Slice.Ordered.Sections.far_large`](src/Erdos1020General/SectionInfinity.lean#L31). The rank ceilings for $m=4,5,6,7$ are $6,8,15,48$ respectively. All ranks $r\ge3$ are covered from $m=8$. The compiled check of v2.0.0 still tests every far entry.

### [G.1 • Polygonal price](notes/chord/paper/shortlist.tex#L27)
<!-- lem:polygon -->

**Variant.** The modules `RankChordGain`, `RankCutline` and `RankCover` prove the identity, the cut line and the inequality on the half-line in the form used by `Slice.Traces.Low.proved`.

### [G.2 • Certificates on a line](notes/chord/paper/shortlist.tex#L144)
<!-- lem:line -->

**Variant.** `LowLine.product_error` and `LowLine.Frame.Ok.mul_sound` in `LowLineBall` are the product rule for stored integers. `LowLine.certificate` in `LowLineCert` gives the final sign, with the weights and columns of the low region built in. Its counterpart for $m=3$ is in `LowLineFourCert`. For $r=3$, [`RankThree.certificate`](proof/src/Erdos1020General/RankThreeCert.lean#L11) uses exact polynomials and not this lemma.

## Other arguments in the paper

- **Appendix A** gives a separate six-coordinate calculation for three rows. [`ThreePatterns.tight`](src/Erdos1020General/ThreeRigidity.lean#L91) uses a pattern hypothesis. This distribution does not supply a Lean proof of that entire calculation. **Appendix D** is the route of v2.0.0 for three rows, used in [`Dyad.Passed.base`](src/Erdos1020General/DyadExclude.lean#L60). It inducts on rank starting with graphs, and uses the same witness test for three rows. The complete proof keeps this induction and the reduction to regions in [`TriReduction`](src/Erdos1020General/TriReduction.lean), but replaces the witness test by [`Tri.excludes_three`](proof/src/Erdos1020General/TriJoin.lean#L194), outlined in Appendix G. That theorem treats every rank at once. [`Pocket.Eight.excluded`](src/Erdos1020General/PocketExample.lean#L50) gives an unconditional small example.
- **Appendix B** is covered by 1.1 above. **Appendix C** is a second, external arithmetic check. Neither the search procedure nor every step of either external reader has a verified implementation here.
- The [review guide](REVIEW.md) points to the most consequential checks. This concordance records the correspondence of statements. It does not certify every intermediate display or constitute independent mathematical review.
