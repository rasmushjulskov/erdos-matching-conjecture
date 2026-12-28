# Palomar Registry compatibility & submission status

> **This page is about v3.0.0 and its earlier versions, not about the current proof.** The recommended proof is v4.0.0. Start with the [README](../README.md). Use the commands on this page in a clone of the [tag v3.0.0](https://github.com/rasmushjulskov/erdos-matching-conjecture/tree/v3.0.0).

**Not submitted to or endorsed by the Palomar Registry.** The two elementary
special cases in [Solution.lean](Solution.lean) (`k = 1` and `n = r*k - 1`)
exercise Palomar's multi-kernel Comparator harness locally and in GitHub
Actions CI. They leave the open unconditional target `Erdos1020.erdos_1020`
unproved inside this harness and are **not** intended for Palomar Registry
submission: Palomar's
[research-interest criteria](https://github.com/PalomarRegistry/PalomarPolicy/blob/12dfdf712ddf2a51e3663b768ca4980a0a02583b/CONTRIBUTING.md#1-decide-whether-the-result-is-suitable)
exclude elementary special cases presented as research contributions. A future
unconditional formalization of `Erdos1020.erdos_1020` would require its own
Comparator run, assessment, literature account, and review.

## Statement provenance

Public sources and rules were checked on 20 December 2026.

* The source is [Erdős Problem 1020](https://www.erdosproblems.com/1020).
  The precise parameter range, natural-number arithmetic and formal meaning
  follow [Google DeepMind's formalization](https://github.com/google-deepmind/formal-conjectures/blob/eba4bb653e77d345ced35adab1a25d20ca460701/FormalConjectures/ErdosProblems/1020.lean#L50-L76).
  In particular `k` counts the forbidden edges. The three definitions are
  [matching](https://github.com/google-deepmind/formal-conjectures/blob/eba4bb653e77d345ced35adab1a25d20ca460701/FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean#L116-L117),
  [extremal number](https://github.com/google-deepmind/formal-conjectures/blob/eba4bb653e77d345ced35adab1a25d20ca460701/FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean#L184-L185)
  and `Erdos1020.f`. The transcribed declarations retain the upstream bodies.
  We reduced imports, adapted comments and removed catalogue annotations.
  The generated cases specialize the two binders described in [README](README.md).
* The [pins](pins.json) identify the exact upstream revision and SHA-256
  digests. The [compatibility check](check_compat.py) uses the upstream
  [manifest](https://github.com/google-deepmind/formal-conjectures/blob/eba4bb653e77d345ced35adab1a25d20ca460701/lake-manifest.json)
  with Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.
  It compiles the original `Hypergraph.Basic`, `SetFamily.PropertyB` and
  `Hypergraph.Finite` modules and extracts only `f` from the problem file.
  It imports neither the catalogue nor the unproved theorem.
* This standalone harness uses [Lean 4.37.1](https://github.com/leanprover/lean4/commit/6be762c4573d467cf3159beda61a8e74cc269a36)
  and [the matching Mathlib](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lean-toolchain).
  The lockfile comes from [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate/blob/40509cb5b9a2721d6b662ad4f44dcb59e1b7d3b6/lake-manifest.json)
  with only the package name changed. Its [verification script](https://github.com/PalomarRegistry/PalomarTemplate/blob/40509cb5b9a2721d6b662ad4f44dcb59e1b7d3b6/scripts/verify-comparator.sh)
  informed the local kernel setup. Template workflows are excluded.

## Rights, responsibility and automation

The Formal Conjectures Authors hold the upstream 2026 copyright notice.
[MatchingSpec.lean](MatchingSpec.lean) preserves it and identifies our changes.
Keep that notice on both generated Challenges. Preserve the upstream
[licence](https://github.com/google-deepmind/formal-conjectures/blob/eba4bb653e77d345ced35adab1a25d20ca460701/LICENSE),
the [template licence](https://github.com/PalomarRegistry/PalomarTemplate/blob/40509cb5b9a2721d6b662ad4f44dcb59e1b7d3b6/LICENSE)
and applicable notices for any reused code. The included
[Apache-2.0 text](licenses/Apache-2.0.txt) documents those third-party sources.
The repository-level MIT licence (`../LICENSE`) covers the new code in this
repository. See also `../THIRD-PARTY-NOTICES.md` and
[Apache-2.0 §4](https://www.apache.org/licenses/LICENSE-2.0.html#redistribution).

[formalization.yaml](formalization.yaml) is a
[Palomar v0.4 metadata file](https://github.com/mathlib-initiative/formalization.yaml/blob/99c678e569c7c4c0772db297c5ddd5e4c9b6322e/schema/v0.4.schema.json)
scoped **strictly to the two elementary cases in this directory** (author and
responsible maintainer: Rasmus Hjulskov; licence: MIT). An AI coding assistant
(GPT family) prepared the special-case proof terms, adapted the
definitions, wrote and ran the checks, and drafted the documentation for this
harness. The [repository README](../README.md) and [paper](../notes/chord/FiniteMatching.pdf)
describe the use of AI for the computer-assisted proof. There has
been no independent human mathematical review or Palomar Registry review.

## Inspect the harness metadata locally

From this directory, the optional check needs Python 3.11+ and PyYAML
(tested with 6.0.2). The download is a public source archive. The script
checks its SHA-256 before importing selected validation functions. It makes
no network requests and invokes no submission workflow.

```sh
mkdir -p build
curl -fsSL --retry 2 https://codeload.github.com/PalomarRegistry/PalomarSubmission/tar.gz/c18d9ea8e9c24a9e334bc0e6c0900b241162ea92 -o build/PalomarSubmission.tgz
nice -n 15 python3 check_release.py
```

The [recorded output](evidence/draft.json) captures source and configuration
checks for each stage, toolchain minimum, manifest parsing, and metadata
checks. `authors`, `responsible_maintainers`, and `license` are populated in
`formalization.yaml`; exit **2** remains expected solely because
`check_release.py` treats `verification/` as a standalone project root (whereas
the repository's MIT `LICENSE` file lives at `../LICENSE`), and because this
directory is not a Palomar submission. The script does not certify a proof or
perform registry review.

## Conditions for a future Palomar submission

Recheck the [submission guide](https://palomar-registry.org/how-to-submit),
[policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/12dfdf712ddf2a51e3663b768ca4980a0a02583b/CONTRIBUTING.md)
and [protocol](https://github.com/PalomarRegistry/PalomarPolicy/blob/12dfdf712ddf2a51e3663b768ca4980a0a02583b/docs/specification.md)
before any future submission of a complete unconditional proof.

1. Establish the exact unconditional claim, update `formalization.yaml`
   (including AI, review, source, and limitations fields) to cover the full
   formalization, and place the standalone `LICENSE` at the submitted project
   root.
2. Follow the [porting checklist](full/README.md#porting-a-finished-proof).
   Review binder order, definitions, and all hypotheses against a fresh
   upstream pin. Resolve all conditional Lean hypotheses and certificate
   obligations inside the Lean kernel, then run `./verify full --from-source`.
3. Submit a dedicated standalone snapshot containing only the complete
   unconditional proof project, accurate metadata, licence files, and
   mathematical account, pointing to an exact 40-character public commit and
   one Comparator configuration path.
4. Audit every Lean source, including generated certificates. Use the module
   system, regular files, and at most 10,000 lines per source. Keep the
   Challenge below the preferred 300 lines and 32 KiB and within the hard
   1,000-line and 100 KiB limits. Keep its imports inside canonical Mathlib
   and Lean. The lockfile must resolve to exact, credential-free revisions.
   [The minimum Lean version](https://github.com/PalomarRegistry/PalomarSubmission/blob/c18d9ea8e9c24a9e334bc0e6c0900b241162ea92/toolchains.json)
   is 4.35.0-rc2 at this pin. Match Mathlib's exact toolchain.
5. Account for the difference between the template and
   [Palomar's verifier](https://github.com/PalomarRegistry/PalomarSubmission/blob/c18d9ea8e9c24a9e334bc0e6c0900b241162ea92/README.md).
   The verifier protects the canonical import closure and exports, runs
   Lean and requires con-ron replay. NanoDa is advisory there. Our Linux
   run requires all three locally. It cannot confer registry verification,
   rendering, editorial approval, registration or independent review.

While `.github/workflows/ci-verify.yml` runs this verification harness in CI
for transparency, nothing in this repository submits to or opens a pull request
against the Palomar Registry.
