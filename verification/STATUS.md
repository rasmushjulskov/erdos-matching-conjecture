# Erdős 1020 verification status · 20 December 2026

> **This page is about v3.0.0 and its earlier versions, not about the current proof.** The recommended proof is v4.0.0. Start with the [README](../README.md). Use the commands on this page in a clone of the [tag v3.0.0](https://github.com/rasmushjulskov/erdos-matching-conjecture/tree/v3.0.0).

**Two special cases passed locally and in CI. The full unconditional target is open.**
Nothing here has been submitted to or endorsed by the Palomar Registry, and no independent peer review has taken place.

| Target | Result |
|---|---|
| `Erdos1020.erdos_1020_one` | Proved for every `r ≥ 3`, `k = 1`, `n ≥ r - 1`. |
| `Erdos1020.erdos_1020_boundary` | Proved for every `r ≥ 3`, `k > 0`, `n = r*k - 1`. |
| `Erdos1020.erdos_1020` | Statement checked. No full proof. The remaining range here is `r ≥ 3`, `k ≥ 2`, `n ≥ r*k`. |

Both [proofs](Solution.lean) report exactly `propext`, `Classical.choice`
and `Quot.sound`. The open upstream theorem is never imported.

## What ran

* [Linux arm64](evidence/linux.json) ran in a local Debian 13 VM, one CPU
  and 4 GiB RAM. Starting with an empty project build directory, Lean 4.37.1
  built the required dependencies from source. [Comparator](evidence/comparator/positive.json)
  reported `sandboxed: true`, accepted both statements and passed the axiom
  check, Lean, con-ron and NanoDa. The VM was removed after the run.
* [macOS arm64](evidence/macos.json) used a fresh project and the targeted
  Mathlib cache. Comparator ran without the Linux sandbox, with Lean and
  con-ron. Both platforms also replayed the two modules with `leanchecker`.
  A separate export of the named results passed Lean, con-ron and NanoDa
  on each platform. Its SHA-256 matched across platforms
  (`febd0aea9e6e52e11adc6236bd35c7ac836f28c78caeffa80e8f2204209d462b`).
* [Upstream compatibility](evidence/upstream.json) passed on Lean 4.34.1
  with the pinned upstream Mathlib. The original hypergraph modules, an
  isolated copy of the definition of `f` and the unchanged solution all
  passed module replay. [Source checks](pins.json) matched the definition
  bodies and full header against [DeepMind's statement](https://github.com/google-deepmind/formal-conjectures/blob/eba4bb653e77d345ced35adab1a25d20ca460701/FormalConjectures/ErdosProblems/1020.lean#L73-L76).

## Negative controls

All five altered solutions compiled and exported on both platforms.
The links below point to the sandboxed Linux reports.

| Deliberate change | Rejection |
|---|---|
| [Weaken equality to ≤](evidence/comparator/weaker.json) | Statement mismatch |
| [Add `n ≤ 10`](evidence/comparator/hypothesis.json) | Statement mismatch |
| [Derive the result from a new axiom](evidence/comparator/axiom.json) | Illegal axiom `Erdos1020.forbidden` |
| [Rename the singleton case as the full result](evidence/comparator/case-as-full.json) | Full statement mismatch |
| [Redefine `f` to equal the answer](evidence/comparator/definition.json) | Constant mismatch for `Erdos1020.f` |

All three kernels accepted a valid control and rejected its ill-typed
variant. NanoDa rejected the bad input with its definitional equality
assertion and exit 101. The other checkers reported type mismatches.

## What remains

`./verify status` and `./verify full` both exit **2**. The generated full
Challenge compiles with its one expected hole. Its default project build
exits 1 because `FullSolution.lean` is absent. A direct macOS Comparator run
exported the full statement, failed at `build_solution` and skipped comparison.
The [separate Lean 4.34.1 core](full/README.md) proves the harmonic,
moment, coverage, three-row and high-variance reductions.
[`Erdos1020.Dyad.problem`](../src/Erdos1020General/DyadStatement.lean#L56)
derives the conjecture from `Dyad.verify w = true` on 6,061 entries.
The compiled checker returned true. A kernel proof of that premise
remains open. This Lean 4.37.1 harness imports none of the core modules.

The [metadata check](evidence/draft.json) also exits **2**: `authors`,
`responsible_maintainers`, and `license` are populated in
[formalization.yaml](formalization.yaml), but `check_release.py` inspects the
standalone `verification/` directory as its own project root (whereas the
repository's MIT `LICENSE` lives one level up at `../LICENSE`). These cases
remain elementary verification tests and are not a Palomar Registry submission.
See [reproduction commands](README.md#reproduce) and [Palomar compatibility notes](RELEASE.md).
The archived reports are local observations. Only a fresh run checks a proof.
