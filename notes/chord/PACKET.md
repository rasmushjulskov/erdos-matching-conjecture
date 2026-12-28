# Contents of the review materials

> **This page is about v3.0.0 and its earlier versions, not about the current proof.** The recommended proof is v4.0.0. Start with the [README](../../README.md). Use the commands on this page in a clone of the [tag v3.0.0](https://github.com/rasmushjulskov/erdos-matching-conjecture/tree/v3.0.0).

The [repository README](../../README.md) records the current scope. The proof is computer-assisted, and no human has refereed it.

- Read the [paper](FiniteMatching.pdf) with the [two-page guide](../../ReviewGuide.pdf) and the [concordance](../../THEOREMS.md).
- To check the complete proof, which has no computational premise, follow [proof/README.md](../../proof/README.md). It needs a Git clone and the `erdos-1020-proof-*.tar.xz` archives of the release.
- To repeat the earlier compiled check of v2.0.0, use a Git clone and the compact witness ZIP and follow [VERIFYING.md](../../VERIFYING.md). There the kernel verifies an implication and compiled execution checks its premise.
- A [source inventory](../../meta/sources.sha256) and [input manifest](../../meta/verification-assets.json) distinguish the Git files from the three external archives of that earlier check. Either the compact ZIP or the pair of original ZIPs is sufficient.
- An optional source-only ZIP contains the project files under `finite-matching/`. It supports reading, running the arithmetic tools and rebuilding the mathematical implication. Use a Git clone for a transcript tied to a revision. The archives contain no Lean build cache.
- See [REPLAY.md](REPLAY.md) for the separate calculations behind the appendices and the original seven-region cover.
