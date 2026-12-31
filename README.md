# Erdős matching conjecture · Problem 1020 · v4.0.0

**A short proof of the whole theorem, with a complete Lean proof.** It is computer-assisted, and no human expert has reviewed it yet. The reviews so far were done by AI systems.

[Paper](paper/TwoDeletions.pdf) (25 pages) · [Lean package](https://github.com/rasmushjulskov/erdos-1020-lean/tree/84f691a8784686f5f7766953cb24e7b17d12a8f7) · [Certificates and Python program](https://github.com/rasmushjulskov/erdos-matching-conjecture/releases/download/v4.0.0/erdos-1020.zip) · [Version 3.0.0](https://github.com/rasmushjulskov/erdos-matching-conjecture/tree/v3.0.0)

## Statement

Let $f(n,r,k)$ be the largest size of a family of $r$-subsets of an $n$-element set with no $k$ pairwise disjoint members. For $r,k\ge1$ and $n\ge kr-1$,

$$
f(n,r,k)=\max\left\{\binom{kr-1}{r},\ \binom nr-\binom{n-k+1}r\right\}.
$$

The first number counts all $r$-sets on $kr-1$ points, a *clique*. The second counts all $r$-sets that meet a fixed set of $k-1$ points, a *star*.

For $n\ge kr$ and $k\ge3$ the families of this size are exactly either construction attaining the maximum, including both at a tie. For example, both have 21 members for $k=4$, $r=2$, $n=9$. For $k=2$ they are the stars if $n>2r$, and the families with one set from each complementary pair if $n=2r$. For $n<kr$ the only one is the whole layer.

## The proof

For $n=kr-1$ the whole layer is extremal. For $n\ge kr$ we may assume that the family is shifted, that is, closed under replacing a point by a smaller unused point. Restrict it to the first $kr$ points and split it at point $kr$. This gives two families on $kr-1$ points, of $r$-sets and of $(r-1)$-sets, and one linear inequality between their densities remains to be proved. The proof is by induction on $k+r$. Averages over disjoint sets, and over sets from which one of two points is deleted, turn a counterexample into a solution of a system of polynomial matrix inequalities. The coefficients stay bounded as $k$ and $r$ grow. So 229 certificates, each for a whole rectangle of parameters, show that there is no solution.

Each certificate gives integer coefficients for a weighted sum of squares. The paper describes the inequality it certifies on its rectangle.

## What is checked

| Part | How | What to trust |
| --- | --- | --- |
| Problem 1020: the value for $r\ge3$, $k\ge1$, $n\ge kr-1$ | `Erdos1020.erdos_1020` in `Solution.lean`, with the statement of [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/1020.lean) | Lean's kernel. The axioms are `propext`, `Classical.choice` and `Quot.sound`. |
| The value for all $r,k\ge1$ and $n\ge kr-1$ | `Erdos1020.Proved.sizes` in `Equality.lean` | Lean's kernel, same axioms. |
| All extremal families for $k\ge2$ | `Erdos1020.Proved.maximizers` in `Equality.lean` | Lean's kernel, same axioms. |
| `Proved.problem`, `Proved.sizes` and `Proved.maximizers` in `Equality.lean`, with everything they use. `Proved.problem` has the same statement as `erdos_1020`. | con-ron, a second checker, as distributed with Lean 4.37.1: 36,581 declarations passed, including those from Mathlib | con-ron and the export from Lean. |
| The 229 certificates without Lean | the Python program, with exact arithmetic | Python and about 2,000 lines of code. The rest of the proof is in the paper. |

Lean's kernel recomputes all 229 certificates. The proof has no `sorry` and no `native_decide`. `Challenge.lean` contains one `sorry` on purpose, because Palomar wants the bare statement there, and the proof does not use it. A clean build of all 507 Lean files on a Mac, one file at a time and with Mathlib already built, passed in 51 minutes.

The [checking program of the Palomar registry](https://github.com/PalomarRegistry/PalomarSubmission/tree/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8) also passed, in our own run in a Linux virtual machine. It built `Solution.lean`, compared its statement with `Challenge.lean` and checked the axioms, and Lean's kernel and con-ron both checked `Erdos1020.erdos_1020` (36,385 declarations in con-ron), without an error. This took 150 minutes. The run does not cover `Equality.lean`. It is not a verdict of the registry: we used one ARM processor, and the registry uses 16 x86-64 processors and does not accept a machine like ours.

A third checker, NanoDa, accepted `Erdos1020.erdos_1020` in the [Palomar registry's own run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/52281578986) on 28 December 2026, after v4.0.0 was published. It had run out of time or memory in our earlier runs. It has not checked `Equality.lean`. The registry's review is still pending.

The other checks above used an earlier state of the package with the same Lean files. Only its notice, README, `formalization.yaml` and the script `ci/check.sh` have changed since.

Lean does not check that the paper explains the proof well, or that it credits earlier work correctly.

## Check it yourself

**The certificates.** This needs Python 3.12 or later and nothing else.

```sh
python3 -I -S erdos-1020.zip
```

Our full runs took between 23 and 26 minutes on one core of a laptop. A successful run ends with `Covered all three cases with 229 rectangles, minimum margin 0.00785499`.

In the archive, the identity mentioned in the comment on `insert` in `code/averages.py` is (11) in the paper. The paths in the opening comment of `code/flint.py` refer to an earlier directory layout. Use the command above.

**The Lean proof.** In the Lean package:

```sh
lake exe cache get
lake build Challenge Solution Equality
ci/check.sh
```

The sources take about 23.5 MB. The largest files need up to about 8.5 GB of memory each. In our runs on a laptop, the 229 certificates alone took between 30 and 33 minutes of processor time.

## What is in this repository

| Place | Content |
| --- | --- |
| [`paper/`](paper/TwoDeletions.pdf) | the paper of v4.0.0, as PDF and [TeX](paper/TwoDeletions.tex) |
| [`erdos-1020/`](erdos-1020/README.txt) | the 229 certificates and the Python program, the same files as in `erdos-1020.zip`. In a clone, `python3 -I -S erdos-1020` runs the check. |
| all other folders, and the pages REVIEW, VERIFYING, THEOREMS, MAP and ReviewGuide | the proof of v3.0.0 and its earlier versions. v4.0.0 does not need them. Their instructions belong to the [tag v3.0.0](https://github.com/rasmushjulskov/erdos-matching-conjecture/tree/v3.0.0). |

The Lean proof of v4.0.0 is not in this repository. It has [its own](https://github.com/rasmushjulskov/erdos-1020-lean/tree/84f691a8784686f5f7766953cb24e7b17d12a8f7).

## Which version to use

v4.0.0 is the recommended proof. It proves the same theorem as [v3.0.0](https://github.com/rasmushjulskov/erdos-matching-conjecture/tree/v3.0.0), whose Lean sources take about 15 GB, by a different and much shorter route. v3.0.0 remains available, and we know of no error in it. The new proof uses neither its numerical part nor its final theorem. It shares preliminary lemmas with v3.0.0, and the argument that finds the extremal families.

AI referees at Erdős Problem a Day [reviewed v2.0.0 and v3.0.0](https://erdosproblemaday.com/submission/cfk54v). Their verdict is VERIFIED (computer-assisted). For v3.0.0 they audited the public run and the sources, and did not rebuild the proof. The site says that its verdict is not community acceptance and that the prose of the paper was not refereed. The review does not cover v4.0.0.

### Correction to v3.0.0

28 December 2026. The [paper of v3.0.0](https://github.com/rasmushjulskov/erdos-matching-conjecture/blob/v3.0.0/notes/chord/FiniteMatching.pdf) lacks a credit. In Appendix B, "Equality for arbitrary families", the paragraph ["Reversing one shift"](https://github.com/rasmushjulskov/erdos-matching-conjecture/blob/v3.0.0/notes/chord/paper/equality.tex#L21) shows that an extremal family is a clique or a star if one shift turns it into one. The paragraph names no source for this step. The paper cites the two works below, but not here. This should be added to the paragraph:

> This step, with the colouring of $(r-1)$-sets, is also in [Iarovikova et al.](https://arxiv.org/abs/2612.23446), Lemma 3. For $k=3$ and the star, the step is also in the [informal proof of wispiANt](https://github.com/wispiANt/lean-proofs/blob/028de0c3269198abdcb8d6b70db9da5092fbee82/erdos-matching-three/informal-proof.md), Section 1.

No statement and no proof changes. The published files of v3.0.0 stay as they are. The paper of v4.0.0 gives this credit in Appendix A.

## Related work

We make no claim of priority. The paper has the full list. We have not verified the 2026 preprints.

- **The two layers.** The two-layer inequality and its use for the conjecture are due to Open Math Agents ([first reduction](https://github.com/lefttosolve2/open-math-agents/blob/0927eadee18245a971a14cd75e56391d770b1744/reductions/Erdos1020.erdos_1020.R1.H2.R1.H2.R3.lean), [second reduction](https://github.com/lefttosolve2/open-math-agents/blob/0927eadee18245a971a14cd75e56391d770b1744/reductions/Erdos1020.erdos_1020.R1.H2.R1.H2.R3.H3.R1.lean), contributor jaredsaintaubin) and Javi Lopez ([five sets](https://github.com/Javilop/erdos-1020-five-sets), [six sets](https://github.com/Javilop/erdos-1020-six-sets)). [Iarovikova et al.](https://arxiv.org/abs/2612.23446) (Appendix E) prove its analogue for random sets, by a similar induction.
- **Disjoint averaging.** The slack estimate and the variance bound from it, the squares on successes and failures, the reassignment of labels, the degrees of the exterior family, the loss on the first points and the reversal of a shift have counterparts in Iarovikova et al. Averages over disjoint sets are also central in [Ling](https://arxiv.org/abs/2612.27190), who controls the degrees of an exterior family as well.
- **Swaps.** Swaps of two points, weighted by the difference of their influences, are in [Yang](https://doi.org/10.5281/zenodo.25443111), together with a finite reassignment of labels. They also occur in the informal proof of wispiANt for $k=3$.
- **Origin of the shared steps.** Our proof was developed with knowledge of the methods of Yang and of Iarovikova et al., through our own notes on them. We claim no independent origin for the shared steps.
- **Lean.** Thirteen unchanged modules come from [wispiANt](https://github.com/wispiANt/lean-proofs/tree/028de0c3269198abdcb8d6b70db9da5092fbee82/erdos-matching-three).
- **Other proofs of the bound.** Zhi Ling has published [EMC-full](https://github.com/lingium/EMC-full/tree/4339dc10a54421164e6c893487cf028e838d2120), a Lean proof of the bound for all parameters, adapted from an earlier version of ours with credit. We rebuilt the proof files of this commit, and all 375 modules passed a separate kernel replay. Jiasheng Yang [separately claims](https://doi.org/10.5281/zenodo.25443111) a computer-assisted proof for $3\le k\le15$, which we have not verified.
- **Random sets.** The star bound for random sets with $p\le1/k$ is due to [Bence-Muk](https://arxiv.org/abs/2612.18564) for $k=3$ and to [Fangge Cui](https://zenodo.org/records/25219369) for all $k$. [Iarovikova et al.](https://arxiv.org/abs/2612.23446) (Appendix E) prove a two-layer form at $p=1/k$ for all $k$. This proof does not use it.

## Authorship and materials

The author is Rasmus Hjulskov, who directed the work and did not check the mathematics. AI coding and reasoning assistants (including models from the Claude, GPT, and Gemini families) found and wrote the proof, the certificates, the Lean proof and the texts under the author's direction.

Original code is under the [MIT license](LICENSE), original text and certificate data under [CC BY 4.0](LICENSE-DATA), and the Lean package of v4.0.0, which has [its own repository](https://github.com/rasmushjulskov/erdos-1020-lean/tree/84f691a8784686f5f7766953cb24e7b17d12a8f7), under Apache 2.0. See the [third-party notices](THIRD-PARTY-NOTICES.md). Use [CITATION.cff](CITATION.cff) to cite this work. When you report a check, include the Git revision and the SHA-256 of the archive.

The same citation in BibTeX:

```bibtex
@misc{hjulskov-two-deletions,
  author = {Hjulskov, Rasmus},
  title  = {Two deletions and the {Erd{\H{o}}s} matching conjecture ({Erd{\H{o}}s} {Problem} \#1020)},
  year   = {2026},
  note   = {Version 4.0.0, 28 December 2026},
  doi    = {10.5281/zenodo.25707585},
  url    = {https://github.com/rasmushjulskov/erdos-matching-conjecture/releases/tag/v4.0.0}
}
```
