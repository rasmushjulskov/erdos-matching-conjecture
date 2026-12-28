# Source map

> **This page is about v3.0.0 and its earlier versions, not about the current proof.** The recommended proof is v4.0.0. Start with the [README](README.md). Use the commands on this page in a clone of the [tag v3.0.0](https://github.com/rasmushjulskov/erdos-matching-conjecture/tree/v3.0.0).

For a reading order use the [two-page review guide](REVIEW.md). The [concordance](THEOREMS.md) ties the numbered results to declarations. We omit the `Erdos1020.` prefix from names in that namespace. `CheckSigns` is a separate namespace.

| Question | Starting point |
| --- | --- |
| What does the extremal number mean? | [Matching and maximum](src/Erdos1020General/Definitions.lean#L21), [`Problem`](src/Erdos1020General/DyadStatement.lean#L36) |
| What is the local inequality? | [Admissibility and count form](src/Erdos1020General/TwinSections.lean#L22), [`Paper.two_layers`](src/Erdos1020General/PaperStatements.lean#L29) |
| What suffices to prove it? | [`Slice.Obstruction`](src/Erdos1020General/ChordObstruction.lean#L15), [`Slice.AnalyticInput`](src/Erdos1020General/ChordConclusion.lean#L15), [`Slice.AnalyticInput.chord`](src/Erdos1020General/ChordConclusion.lean#L34) |
| How do families produce moments? | [`Slice.Traces.Moments.realize`](src/Erdos1020General/MomentSetup.lean#L96) |
| Why does a passing test suffice? | [`Dyad.reject_bytes`](src/Erdos1020General/DyadScore.lean#L54), [`Dyad.Passed.no_loss`](src/Erdos1020General/DyadExclude.lean#L50), [`Dyad.Passed.complete`](src/Erdos1020General/DyadTheorem.lean#L11) |
| What is run? | [`Dyad.verify`](src/Erdos1020General/DyadRoster.lean#L86), [`CheckSigns.direct`](notes/chord/readback/CheckSigns.lean#L74) |
| Where is the proof without a premise? | [`Proved.problem`](proof/Statements.lean), [its modules and check](proof/README.md) |
| What follows? | [`Dyad.problem`](src/Erdos1020General/DyadStatement.lean#L56), [`Dyad.sizes`](src/Erdos1020General/DyadTheorem.lean#L32), [`Rigidity.classified`](src/Erdos1020General/PairAll.lean#L105) |
| Can pieces use different witnesses? | [`Dyad.passed_iff`](src/Erdos1020General/DyadJoin.lean#L86) |
| How can I compare with the public conjecture? | [Comparison source](notes/chord/upstream/Statement.lean), [transcript](notes/spectra/chord-upstream.txt) |

For the complete proof, the [module list](meta/full/modules.tsv) and the [plan](meta/full/plan.json) give all 11,179 modules, the 20 jobs and the 19 archives. The next two manifests belong to the earlier route. The [core manifest](meta/lean-closure.json) lists 637 modules in build order. The [verifier manifest](meta/dyad.sha256) lists the 553 needed for `DyadStatement`. The other roots also cover the three-row example, the far-region appendix, equality for two rows and the paper corollaries. The [source inventory](meta/sources.sha256) covers the checkout except for Git metadata and the inventory itself. [Witness manifests](meta/verification-assets.json) cover the separate ZIP files.

Two historical source comments may help orient a reader. The optional `K4Base` interface at the end of [Definitions.lean](src/Erdos1020General/Definitions.lean) describes a separate four-row argument. No instantiation of that interface is needed here. The packet mentioned in [CertAtlas.lean](src/Erdos1020General/CertAtlas.lean) is the original [seven-region list](notes/chord/exact/cover.txt). Its high region is handled by [`Slice.Traces.Pencil.below_high`](src/Erdos1020General/PencilComplete.lean#L32) in the main proof. The commands are in [proof/README.md](proof/README.md) for the complete proof and in [VERIFYING.md](VERIFYING.md) for the earlier route.
