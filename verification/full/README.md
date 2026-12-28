# Full target · open (not unconditionally formalized)

> **This page is about v3.0.0 and its earlier versions, not about the current proof.** The recommended proof is v4.0.0. Start with the [README](../../README.md). Use the commands on this page in a clone of the [tag v3.0.0](https://github.com/rasmushjulskov/erdos-matching-conjecture/tree/v3.0.0).

[The header](statement.lean.in) is the verbatim theorem declaration through
`:= by` at [DeepMind commit eba4bb65](https://github.com/google-deepmind/formal-conjectures/blob/eba4bb653e77d345ced35adab1a25d20ca460701/FormalConjectures/ErdosProblems/1020.lean#L73-L76).
It uses `r ≥ 3`, `k > 0` and `n ≥ r * k - 1`. Here `k` counts the forbidden
disjoint edges, with no shift by one. Natural subtraction in `n - k + 1`
is left associative. The catalogue metadata is omitted.

From the verification directory, `./verify stage full` creates a Mathlib-only
`FullChallenge.lean` and installs [this configuration](comparator.json) as the
staged project's `comparator.json`. Its sole target is `Erdos1020.erdos_1020`.
The special cases have different names, a different Challenge and a different
configuration. In that stage, `lake build FullChallenge` checks the statement
and emits the expected warning about its missing proof. A plain `lake build`
requires `FullSolution.lean` and fails while that file is absent.

`./verify full` returns 2 until a complete unconditional proof is supplied in
this directory. It checks a candidate independently of previous runs. Renaming
a special case to the full declaration is an explicit negative test. Neither a
proof of a conditional implication nor a successful special-case run accepts
the full statement.

## What the two Lean projects check

The [Lean 4.34.1 core](../../src/Erdos1020General/) has 637 modules,
including 13 in [src/EMC](../../src/EMC/). Its [CI check](../../ci/verify-lean-core.py)
runs separately. This standalone Lean 4.37.1 harness imports none of them.

### Proved in the Lean 4.34.1 core

* [`Erdos1020.Dyad.problem`](../../src/Erdos1020General/DyadStatement.lean#L56)
  derives the full problem, including `k = 1`, from the single premise
  [`Dyad.verify w = true`](../../src/Erdos1020General/DyadRoster.lean#L86).
  [`Rigidity.classified`](../../src/Erdos1020General/PairAll.lean#L105)
  classifies equality for `k ≥ 2` under the same premise.
* The core proves the harmonic, moment and coverage reductions.
  [`Dyad.Passed.base`](../../src/Erdos1020General/DyadExclude.lean#L60)
  handles the three-row induction, and
  [`PencilComplete.lean`](../../src/Erdos1020General/PencilComplete.lean)
  excludes the high-variance region in the kernel.
  [`CertRegions.by_pieces`](../../src/Erdos1020General/CertRegions.lean)
  records the earlier four-hypothesis route.

### What remains for an unconditional proof in this harness

1. Prove the numerical premise in the kernel for the 6,061 entries.
   The [compiled checker](../../VERIFYING.md) returned true on the
   supplied data. That run does not supply a Lean proof term. An equivalent
   route proves acceptance piece by piece and uses
   [`Dyad.passed_iff`](../../src/Erdos1020General/DyadJoin.lean#L86).
2. Port the finished proof to Lean 4.37.1 and connect it to
   [`MatchingSpec.lean`](../MatchingSpec.lean). The harness can combine the
   [singleton case](../Solution.lean) with the bound for `2 ≤ k`.

### Original seven-region inventory for `k ≥ 4`

The table describes version 1.0.0's [6,383 pieces](../../notes/chord/exact/cover.txt).
Version 2.0.0 also uses [488 three-row pieces](../../notes/chord/exact/triples.txt).
The high-variance argument covers 781 and 29 pieces respectively, 810
in total. This leaves `(6,383 − 781) + (488 − 29) = 6,061` entries for
the compiled checker.

| Region group | Grid | Vary `1/(k-1)` | Vary `1/r` | Vary both | Total |
|---|---:|---:|---:|---:|---:|
| Four rows | 147 | 0 | 266 | 0 | 413 |
| General, outside star | 1,680 | 873 | 407 | 311 | 3,271 |
| General, star | 1,260 | 633 | 151 | 655 | 2,699 |
| **Total** | **3,087** | **1,506** | **824** | **966** | **6,383** |

## Porting a finished proof

1. Freeze a standalone release commit. Copy only finished, licensed source
   modules and their actual import closure into a new proof library within the
   standalone project. Record source revisions, authorship, licences and all
   code changes. If reusing the spectral machinery, review the
   [source manifest](../../src/EMC/origin.json) and
   [licence](../../src/EMC/LICENSE) for the thirteen upstream files. Keep build
   products and scratch paths out of the project. Add the library to the Lake
   file, the explicit staging allowlist, module replay, any VM transfer list
   and the reviewed input hashes.
2. Use `module`, the necessary `public import` declarations and public visibility.
   Replace duplicate upstream definitions with `MatchingSpec` or prove exact
   kernel bridges. In particular unfold `EMCStatement` and `emcBound` against
   the pinned equality. Confirm that there is no ambient variable or typeclass
   for a missing mathematical input. Port the interface before large proofs.
3. If using certificates, generate transparent exact Lean literals. Prove
   the checker, split finite decisions into small kernel-checked lemmas and
   assemble the coverage proof. No native decisions, opaque data, runtime
   parsing or external calculations may discharge proof obligations.
4. In `full/FullSolution.lean`, import the finished proof and the singleton
   theorem. State the pinned header inside `namespace Erdos1020`. Split
   `hk` into `k = 1` and `2 ≤ k`. Apply the singleton result in the first
   branch, and `ChordExclusion.matching` with **proved** exclusions, then
   `n` and `hrk`, in the second. An independent proof can bypass this reduction.
5. Check every ported module and its axioms, rerun the case controls and use
   `./verify full --from-source` on Linux. Record the full run separately.
   Update the source inventory, fidelity, mathematical account, metadata
   and release review for the actual new result. Never reuse the case report.
