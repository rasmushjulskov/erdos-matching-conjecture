# Full target · open (not unconditionally formalized)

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

## What the Lean core already proves vs. what remains open

The repository's Lean 4.34.1 proof core (`../../src/Erdos1020General/`, 110
modules total including 12 imported `src/EMC/` modules) is verified separately
in CI (`ci/verify-lean-core.py`). None of those research files are imported by
this standalone Lean 4.37.1 harness.

### Proved in the Lean 4.34.1 proof core
* [ChordStep.lean](../../src/Erdos1020General/ChordStep.lean#L10-L11)
  defines `ThreeExclusion` as `∀ r, 3 ≤ r → IsEmpty (ChordCut 3 r (3*r-1))`.
* [ChordCut.lean](../../src/Erdos1020General/ChordCut.lean#L26-L29)
  defines `ChordExclusion` for `k ≥ 4, r ≥ 3`, and
  [ChordConclusion.lean](../../src/Erdos1020General/ChordConclusion.lean)
  reduces both the matching bound and equality characterization to
  `AnalyticInput`.
* [CertConclusion.lean](../../src/Erdos1020General/CertConclusion.lean)
  proves general certificate soundness (`Certificate.sound` and
  `Certificate.exclude`).
* [CertAtlas.lean](../../src/Erdos1020General/CertAtlas.lean) encodes the
  complete 6,383-piece domain atlas as exact Lean literals and proves
  `plan_valid`, `complete`, and `size` (`= 6383`).
* [CliqueGap.lean](../../src/Erdos1020General/CliqueGap.lean) reduces
  `BoundsInput` to `EnergyInput` and `ExteriorInput`, and
  [CertRegions.lean](../../src/Erdos1020General/CertRegions.lean) (`by_pieces`)
  reduces `AnalyticInput` to four explicit hypotheses:
  `ThreeExclusion`, `PieceInputs`, `EnergyInput`, and `ExteriorInput`.

### Still outside unconditional Lean
To discharge `Erdos1020.erdos_1020` unconditionally inside this harness, the
following obligations from the
[proof guide](../../notes/chord/PROOF.md),
[certificate semantics](../../notes/chord/CHECK.md), and
[reproduction guide](../../notes/chord/REPLAY.md) still remain to be formalized
in Lean:

1. **Three-row base (`ThreeExclusion`).** Derive the exchange and harmonic
   forms from every admissible cut, formalize the 41 forms, low-degree Schur
   bounds through degree 11, and the uniform tail (3,224 boxes) for degrees
   at least 12, and connect the signs to impossibility of a crossing.
2. **Set-family-to-moment derivation (`PieceInputs`, `EnergyInput`, `ExteriorInput`).**
   Derive every moment matrix entry, equality, scalar constraint, energy bound,
   and exterior bound directly from a hypothetical shifted cut, including the
   marked star regions and four-row constants, and connect the Python checker's
   enclosures to `CertConclusion.Certificate.accepted`.
3. **In-kernel certificate sign verification.** Internalize all 6,383 external
   certificate sign checks (currently verified externally by both `python-flint`/Arb
   and pure-stdlib exact integer checkers in `ci-witnesses.yml`) into pure-kernel
   Lean proofs without external assumptions.
4. **Bridging to `MatchingSpec`.** Port the complete proof from Lean 4.34.1 to
   Lean 4.37.1, bridge `EMCStatement` / `emcBound` to `MatchingSpec.lean`, and
   combine `k = 1` ([Solution.lean](../Solution.lean)) with `2 ≤ k`.

### Pinned 6,383-piece covering inventory

The pinned external witness covering (`notes/chord/exact/cover.txt`, 6,383
pieces; reduced from an initial 6,416-piece covering by tightening 906 → 873
bulk $1/(k-1)$ pieces) breaks down as:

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
   [licence](../../src/EMC/LICENSE) for the twelve upstream files. Keep build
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
