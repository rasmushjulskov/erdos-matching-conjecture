# License Scope and Third-Party Notices

**Version 4.0.0.** The program in `erdos-1020/` is original and under the
[MIT License](LICENSE). The paper in `paper/`, the certificates and the texts in
`erdos-1020/` are original and under [CC BY 4.0](LICENSE-DATA). Neither contains
third-party code.
The Lean package has [its own repository](https://github.com/rasmushjulskov/erdos-1020-lean/tree/84f691a8784686f5f7766953cb24e7b17d12a8f7), under
the **Apache License 2.0**. Its
[NOTICE.md](https://github.com/rasmushjulskov/erdos-1020-lean/blob/84f691a8784686f5f7766953cb24e7b17d12a8f7/NOTICE.md) lists every part with another
origin. Among them are the statement and definitions of
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63)
at commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63` and the 13 unchanged
modules by wispiANt named in section 1.
The mathematical credits of v4.0.0 are under [related work](README.md#related-work)
and in the paper.

**Version 3.0.0 and earlier.** The rest of this page is about the other folders.

Original software in this repository — including the original Lean 4 proof
modules under `src/Erdos1020General/`, `proof/` and in the release archives
`erdos-1020-proof-*.tar.xz`, the standalone verification harness under
`verification/`, Python generators and exact verifiers under `notes/` and
`tools/`, scanning and CI scripts (`scripts/`, `tests/`, `ci/`,
`.github/`) — is licensed under the [MIT License](LICENSE).

Original manuscript sources (`notes/chord/paper/*.tex` and compiled
`FiniteMatching.pdf`), original explanatory documentation, and original
certificate index/verification records (`notes/chord/exact/cover.txt`,
`notes/spectra/`, `meta/`) are licensed under [CC BY 4.0](LICENSE-DATA) where
applicable.

Third-party components included or adapted retain their original copyrights and
license terms:

## 1. Spectral filtration and projection Lean modules (`src/EMC/`)

The 13 unchanged Lean 4 modules shipped under `src/EMC/` (`Basic`,
`SpectralCore`, `MomentsCount`, `SwapAvg`, `SpectralK`, `CertificateDefs`,
`SpectralRatio`, `SpectralMixed`, `MomentsProj`, `SpectralResidual`,
`SpectralProj`, `MomentsCompare`, `Moments`) originate from
[wispiANt/lean-proofs](https://github.com/wispiANt/lean-proofs/tree/028de0c3269198abdcb8d6b70db9da5092fbee82/erdos-matching-three)
at commit `028de0c3269198abdcb8d6b70db9da5092fbee82`, licensed under the
**Apache License 2.0**. Their verbatim license text and upstream per-file
SHA-256 provenance manifest are preserved in [src/EMC/LICENSE](src/EMC/LICENSE)
and [src/EMC/origin.json](src/EMC/origin.json) (the manifest records the full
upstream module table; only the 13 modules listed above and pinned in
`meta/lean-closure.json` are shipped here). The complete proof in `proof/` uses
the same 13 modules and no others from that project.

## 2. Formal Conjectures statement definitions (`verification/MatchingSpec.lean`, `src/Erdos1020General/Definitions.lean`)

The definitions `Finset.HasHypergraphMatching`, `Hypergraph.extremalNumber`,
`Erdos1020.f`, and the theorem signature of `Erdos1020.erdos_1020` are excerpted
from [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean` and
`FormalConjectures/ErdosProblems/1020.lean`, pinned at commit
`eba4bb653e77d345ced35adab1a25d20ca460701` in `verification/pins.json`, and
originally at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` in `Definitions.lean`),
Copyright The Formal Conjectures Authors, licensed under the **Apache License
2.0**. The verbatim license text is preserved in
[verification/licenses/Apache-2.0.txt](verification/licenses/Apache-2.0.txt).
The mathematical proof never imports the conjecture as an axiom. The
[statement comparison](notes/chord/upstream/Statement.lean) reads the
upstream proposition in a separate environment and copies only its type
alongside the three definitions.

## 3. PalomarTemplate dependency lockfile & harness pattern (`verification/`)

The dependency lockfile [`verification/lake-manifest.json`](verification/lake-manifest.json)
(with only the package name changed) and multi-kernel Comparator setup in
`verification/` are adapted from
[PalomarRegistry/PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate/tree/40509cb5b9a2721d6b662ad4f44dcb59e1b7d3b6)
at commit `40509cb5b9a2721d6b662ad4f44dcb59e1b7d3b6`, licensed under the
**Apache License 2.0** (text preserved in
[verification/licenses/Apache-2.0.txt](verification/licenses/Apache-2.0.txt)).
This repository is not submitted to or endorsed by the Palomar Registry.

## 4. Mathematical prior art (attribution)

The [related work](README.md#related-work) and
[manuscript bibliography](notes/chord/paper/references.tex) give the sources
and parameter ranges. No claim of priority is made.
- **Two-layer inequality `LS(k, r)` and its implication for EMC:** Javi López
  ([Javilop/erdos-1020-five-sets](https://github.com/Javilop/erdos-1020-five-sets),
  [Javilop/erdos-1020-six-sets](https://github.com/Javilop/erdos-1020-six-sets))
  and Open Math Agents
  ([Ladder reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1020.erdos_1020.R1.H2.R1.H2.R3.H3.R1.lean)).
- Disjoint averaging, reassignment and estimates on exterior families draw on
  [Iarovikova et al.](https://arxiv.org/abs/2612.23446) and
  [Ling](https://arxiv.org/abs/2612.27190).
- **Classical and finite-rank EMC literature:** Erdős–Gallai (1959),
  Erdős–Ko–Rado (1961), Erdős (1965), Kleitman (1968),
  Bollobás–Daykin–Erdős (1976), Frankl (2013, 2017), Frankl–Kupavskii
  (2019, 2022), Bence-Muk (`arXiv:2612.17085`, `arXiv:2612.18564`), and prior
  finite-rank formalizations.

## 5. Compression argument in `src/Erdos1020General/TwinShift.lean`

The proof that repeated shifts terminate follows the compression argument in
Mathlib's `Mathlib/Combinatorics/SetFamily/KruskalKatona.lean` by Bhavik Mehta
and Yaël Dillies, licensed under the **Apache License 2.0** (text in
[verification/licenses/Apache-2.0.txt](verification/licenses/Apache-2.0.txt)).

## 6. External toolchains & libraries (fetched separately)

Lean 4, Mathlib, `leanchecker`, `lake comparator`, `con-ron`, `nanoda_bin`,
Python, `python-flint` (FLINT/Arb), NumPy, SciPy, and Clarabel are obtained
separately from their upstream distributions under their respective licenses.
