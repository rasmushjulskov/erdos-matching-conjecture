# Contents of the review materials

The [repository README](../../README.md) records the current scope. This computer-assisted proof has not been independently reviewed.

- Read the [paper](FiniteMatching.pdf) with the [two-page guide](../../ReviewGuide.pdf) and the [concordance](../../THEOREMS.md).
- To reproduce the main result use a Git clone and the compact witness ZIP, following [VERIFYING.md](../../VERIFYING.md). The kernel verifies an implication. Compiled execution checks its premise. The proof of the complete numerical result in the kernel remains in progress.
- A [source inventory](../../meta/sources.sha256) and [input manifest](../../meta/verification-assets.json) distinguish the Git files from the three external archives. Either the compact ZIP or the pair of original ZIPs is sufficient.
- An optional source-only ZIP contains the project files under `finite-matching/`. It supports reading, running the arithmetic tools and rebuilding the mathematical implication. Use a Git clone for a transcript tied to a revision. The archives contain no Lean build cache.
- See [REPLAY.md](REPLAY.md) for the separate calculations behind the appendices and the original seven-region cover.
