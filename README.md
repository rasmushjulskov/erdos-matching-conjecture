# Erdős matching conjecture · Problem 1020 · v3.0.0

**The Lean 4 kernel checks the whole proof, without a hypothesis.** The value of $f(n,r,k)$ and the classification of the extremal families depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`. A second kernel, [NanoDa](https://github.com/ammkrn/nanoda_lib), has also checked the value for $r\ge3$, which is the range of the public formulation of Problem 1020. It did not check ranks 1 and 2, the classification or the comparison with Formal Conjectures.

The proof is computer-assisted, and no human has refereed it. AI referees at Erdős Problem a Day [reviewed the earlier v2.0.0](https://erdosproblemaday.com/submission/cfk54v) and list its bound as VERIFIED (computer-assisted). That review does not cover v3.0.0. Start with the [statements](proof/Statements.lean) and [how they are checked](proof/README.md).

[Two-page review guide](ReviewGuide.pdf) · [Guide with source links](REVIEW.md) · [Paper](notes/chord/FiniteMatching.pdf) · [Theorem index](THEOREMS.md) · [Check the proof](proof/README.md) · [Earlier compiled check](VERIFYING.md)

## Statement

Let $f(n,r,k)$ be the largest size of a family of $r$-subsets of an $n$-element set containing no $k$ pairwise disjoint members. For $r\ge1$, $k\ge2$ and $n\ge kr$, the asserted value is

$$
f(n,r,k)=\max\left\{\binom{kr-1}{r},\ \binom nr-\binom{n-k+1}r\right\}.
$$

The first construction takes all $r$-sets on $kr-1$ points. The second takes all $r$-sets meeting a fixed set of $k-1$ points. For $k\ge3$ the equality classification permits exactly the constructions attaining the maximum, up to relabeling. A tie allows both.

For $n<kr$ the whole layer is extremal. For $k=2$ and $n=2r$ one takes one member of each complementary pair. For $k=2$ and $n>2r$ only stars occur. For $k=1$ the family must be empty.

## What is checked

We omit the `Erdos1020.` prefix from names in that namespace. `FC9097` and `CheckSigns` are separate namespaces. The main development uses Lean 4.34.1.

### The proof without a premise

| Result | Evidence | What a reader still has to trust or check |
| --- | --- | --- |
| **The complete result**: the value for all $r,k\ge1$, and all maximizers for $k\ge2$. For $k=1$ the family is empty, by [`one_free`](src/Erdos1020General/DyadStatement.lean#L8). | [`Proved.problem`, `Proved.sizes`, `Proved.maximizers`](proof/Statements.lean), 11,179 modules | Lean's kernel, without a hypothesis. The [full check](.github/workflows/ci-full-proof.yml) links it to the [pinned statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/1020.lean). See [what remains to be trusted](proof/README.md#what-remains-to-be-trusted). |
| The value for $r\ge3$, $k>0$, $n\ge rk-1$, once more | NanoDa 0.4.31 on the exported theorem `Stamp.Dispatch.StampTheorem.erdos_1020`, from which `Proved.problem` follows directly, with every declaration it uses | [What this second check covers](proof/README.md#what-remains-to-be-trusted). It does not include `Proved.sizes`, `Proved.maximizers` or the link to the pinned statement. |
| The numerical part | 2,769 strict signs in `proof/src/` and the release archives | Part of the complete result above. General arguments exclude the other cases. The programs that found the numbers are not trusted. |

### The earlier route of v2.0.0

It is kept as a separate check with other data. Here the bound and the classification have the **same single computational premise**, `Dyad.verify w = true`.

| Result | Evidence | What a reader still has to trust or check |
| --- | --- | --- |
| [Public problem](https://www.erdosproblems.com/1020) for $r\ge3$, $k>0$, $n\ge rk-1$ | [`Dyad.problem`](src/Erdos1020General/DyadStatement.lean#L56) implies the [pinned statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/1020.lean) via [`FC9097.problem_eq`](notes/chord/upstream/Statement.lean#L77). | Kernel-checked implication. The [comparison](notes/spectra/chord-upstream.txt) uses the upstream type and three definitions with reduced imports. |
| All sizes and maximizers | [`Dyad.sizes`](src/Erdos1020General/DyadTheorem.lean#L32), [`Rigidity.classified`](src/Erdos1020General/PairAll.lean#L105), [`single_size`](src/Erdos1020General/DyadStatement.lean#L20) and [`one_free`](src/Erdos1020General/DyadStatement.lean#L8) | The first two assume the Boolean premise. The $k=1$ case is unconditional. |
| Two-layer inequality and its equality cases | [`Paper.two_layers`](src/Erdos1020General/PaperStatements.lean#L29) and [`Paper.two_layers_equal`](src/Erdos1020General/PaperStatements.lean#L61) | Same premise. Equality here assumes shifted layers and $k\ge3$. |
| Coverage, moment bounds and certificate soundness | [`Dyad.verify_passed`](src/Erdos1020General/DyadExclude.lean#L24), [`Dyad.Passed.complete`](src/Erdos1020General/DyadTheorem.lean#L11) and the [source map](MAP.md) | The kernel checks the reduction for any witness function. The [axiom audit](notes/spectra/chord-axioms.txt) covers 23,506 declarations in 637 project modules using only `propext`, `Classical.choice` and `Quot.sound` or subsets. |
| Evaluation on the supplied data | [Direct runner](notes/chord/readback/CheckSigns.lean#L74), [execution records](meta/observed-runs.json), [archive digests](meta/verification-assets.json) | Earlier direct runs on the original and compact inputs returned `true`. This step relies on executable Lean code, including compiled integer operations, the runtime and hardware. Reproduce it from the checkout being reviewed. The kernel does not evaluate this Boolean. |
| Separate [multi-kernel harness](verification/README.md) | Lean 4.37.1 on a [different upstream pin](verification/pins.json) | Limited to $k=1$ and $n=rk-1$. Its unconditional full target is open. |

The old four-hypothesis theorem [`Slice.by_pieces`](src/Erdos1020General/CertRegions.lean#L101) is still available. The route of v2.0.0 proves the needed reductions from verifier success, including the three-row induction. The [paper concordance](THEOREMS.md) distinguishes the original seven-region certificate claim, the six-region computation and the parts of the exposition argued only in prose.

## Reproduce the result

**The complete proof.** Follow [proof/README.md](proof/README.md). It needs a Git clone and the 19 source archives of the [v3.0.0 release](https://github.com/rasmushjulskov/erdos-matching-conjecture/releases/tag/v3.0.0), about 4 GB in all. The [full-proof workflow](.github/workflows/ci-full-proof.yml) runs the same check in 20 jobs. With Python 3.11 or later, `python3 -B ci/full/plan.py` checks the plan and the sources in Git without compiling, and `python3 -B tests/test_full_proof.py` tests the checking scripts.

**The earlier compiled check.** Follow the [fresh-clone instructions](VERIFYING.md). The [v2.0.0 release](https://github.com/rasmushjulskov/erdos-matching-conjecture/releases/tag/v2.0.0) includes a single review ZIP with a Git bundle, a reading copy and the compact input. With a Git clone, the only separate file required is `finite-matching-compact.zip` (340,634,155 bytes). The larger original archives are an alternative. The [input manifest](meta/verification-assets.json) gives exact lengths and SHA-256 digests. Source alone is enough for the conditional theorem, the statement comparison and the quick checks.

Run these in a clean checkout for a first inspection. They check the texts, links and sources, require Python 3.10 or later and perform no numerical replay.

```sh
python3 -B -S scripts/leak_scan.py
python3 -B -S scripts/lean_scan.py
python3 -B -S scripts/check_release.py
python3 -B -S tests/test_theorems.py
```

The [core workflow](.github/workflows/ci-verify.yml) specifies a from-source audit and separate tests. The [witness workflow](.github/workflows/ci-witnesses.yml) uses the [v1.0.0 archive manifest](meta/witness-assets.json) to check the original 6,383 entries for $k\ge4$. For the Boolean premise of the earlier route use the direct runner in [VERIFYING.md](VERIFYING.md).

## Related work

Here $s=k-1$ is the largest allowed matching size. The following references describe the scope of related results and the origin of the method. No claim of priority is made.

- [Frankl and Kupavskii](https://arxiv.org/abs/1806.08855) established a linear range for the star bound. For fixed rank and large $s$, [Cao, Liu and Zhang](https://arxiv.org/abs/2608.19118) obtained a near-optimal linear range and [Chi, Sun and Wang](https://arxiv.org/abs/2610.16203) treated all $n\ge(s+1)r$.
- [Wen and Lv](https://arxiv.org/abs/2612.23585) treat sufficiently large $s$ uniformly in the rank and classify maximizers. [Iarovikova et al.](https://arxiv.org/abs/2612.23446) treat sufficiently large $n$ and, in their Appendix E, every $n\ge kr$ for each fixed $k$ and all sufficiently large $r$. [Ling](https://arxiv.org/abs/2612.27190) treats the rainbow problem for large rank plus number of colours. The present argument draws on the last two works for label reassignment, disjoint averaging and exterior degrees.
- For three forbidden disjoint sets see Bence-Muk on [ranks 4–6](https://arxiv.org/abs/2612.17085) and [large rank](https://arxiv.org/abs/2612.18564), and the [all-rank Lean development by wispiANt](https://github.com/wispiANt/lean-proofs/tree/028de0c3269198abdcb8d6b70db9da5092fbee82/erdos-matching-three). This repository uses 13 unchanged modules from that work.
- The two-layer inequality and its use as a reduction appear in [Javi López's five-set project](https://github.com/Javilop/erdos-1020-five-sets) and the [Open Math Agents Ladder reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1020.erdos_1020.R1.H2.R1.H2.R3.H3.R1.lean). López's updated five-set text includes $k=5,6,7$. The [six- and seven-set project](https://github.com/Javilop/erdos-1020-six-sets) treats $k=4$.

In [*The Erdős Matching Problem for $2\le s\le14$*](https://doi.org/10.5281/zenodo.25443111) (20 December 2026), Jiasheng Yang claims a computer-assisted proof of the maximum and all equality cases for $n\ge r\ge1$ and matching number at most $s$, for each $2\le s\le14$. This is $3\le k\le15$ here, since $k=s+1$ is the forbidden matching size. For $r\ge3$, Yang studies the two adjacent ground-set sizes at which the clique gives way to the star. We use a weighted inequality on the two layers of sizes $r$ and $r-1$ on $kr-1$ points. We have not verified Yang's [argument or computational certificates](https://github.com/alexismemb1037-svg/erdos-matching-2-14).

## Authorship and materials

The [manuscript](notes/chord/paper/main.tex) credits Rasmus Hjulskov. AI coding and reasoning assistants (including models from the Claude, GPT, and Gemini families) were used extensively under the author's direction to explore proof strategies, search for and generate certificate witnesses, draft the Lean 4 formalization, build verification tooling, and draft the manuscript text.

The existing [MIT license](LICENSE) covers original code and Lean proofs. [CC BY 4.0](LICENSE-DATA) covers original text, documentation and certificate records where applicable. See the [third-party notices](THIRD-PARTY-NOTICES.md) for retained licenses and provenance. Use [CITATION.cff](CITATION.cff) for the author, title and version. The [v3.0.0 publication record](https://github.com/rasmushjulskov/erdos-matching-conjecture/releases/tag/v3.0.0) is the reference for the release date and version DOI. The DOI in the legacy witness manifest belongs only to v1.0.0. When reporting a check, include the Git revision and the archive digest.
