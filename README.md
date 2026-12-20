# Erdős Matching Conjecture (Erdős Problem #1020)

> **Status: Preprint & computer-assisted proof candidate — external mathematical peer review pending.**
> Please read the **Verification Matrix** below carefully before citing any formal-verification scope.

This repository packages a computer-assisted proof candidate for the Erdős Matching Conjecture (Erdős Problem #1020) for all uniformities $r \ge 1$, matching numbers $k \ge 2$ (plus $k = 1$), and ground-set sizes $n \ge 0$, together with equality classification for $k \ge 3$, its accompanying Lean 4 pure-kernel formalization of the structural/coverage core, two independent numerical/exact certificate verifiers (`python-flint`/Arb rigorous ball arithmetic and zero-dependency Python 3.12 standard-library exact integer arithmetic), and a standalone Palomar-compatible verification harness.

For $k \ge 2$, $r \ge 1$, and $n \ge kr$, the asserted maximum size of an $r$-uniform family on $[n]$ with no $k$ pairwise disjoint edges is:

$$
f(n, r, k) = \max\left\{\binom{kr - 1}{r},\; \binom{n}{r} - \binom{n - k + 1}{r}\right\}.
$$

---

## Verification Matrix & Trust Boundary

We distinguish sharply between what is **machine-checked inside Lean 4's kernel**, what is **verified by two independent arithmetic verifiers**, and what **requires independent human mathematical review**:

| Layer | Scope | Mechanism & Trust Base | Status |
|---|---|---|---|
| **1. Pure-kernel Lean proof core** (`src/EMC/`, `src/Erdos1020General/`, 110 modules) | Combinatorial/spectral reduction (`ChordConclusion.lean`), selector averaging (`SelectorAverage.lean`), equality transfer (`EqualityTransfer.lean`, `GraphRigidity.lean`, `ThreeRigidity.lean`), general certificate soundness (`CertConclusion.lean`), 7-region moment partition (`CertRegions.lean`), `CliqueGap.gap_windows` (`BoundsInput` from `EnergyInput` + `ExteriorInput`), and exact domain coverage of all **6,383** saved parameter pieces (`CertAtlas.lean`). | **Lean 4.34.1** pure kernel (`[propext, Classical.choice, Quot.sound]` only; **0 `sorry`, 0 `native_decide`, 0 `include_str`, 0 `opaque`**). Built from source outside cache, replayed per-module and via 6-root empty-environment `leanchecker --fresh` (covering all 110 modules), with full-environment axiom auditing of every declaration in CI (`ci-verify.yml`). | **Verified (conditional on 4 explicit hypotheses in `CertRegions.by_pieces`)** |
| **2. Palomar multi-kernel harness** (`verification/`) | Pinned `google-deepmind/formal-conjectures` (`eba4bb65`) definitions and full theorem header, unconditional proofs of `k = 1` and `n = r*k - 1`, and 5 adversarial negative controls. **Not submitted to or endorsed by the Palomar Registry.** | **Lean 4.37.1**, sandboxed `lake comparator` (`bubblewrap`), `leanchecker`, `con-ron`, and `nanoda_bin` (`ci-verify.yml`). | **Special cases verified; full unconditional `Erdos1020.erdos_1020` target OPEN** |
| **3. Dual external witness checkers** (`notes/chord/inventory.py`, `notes/chord/exact/verify.py`) | Strict sign verification and independent parameter-domain coverage of all **6,383** certificates (`four`: 413, `bulk`: 3,271, `star`: 2,699), plus the 3-row exact certificate, entropy checker, and direct set-family row comparisons. | Two independent checkers (1: `python-flint`/Arb at 160-bit rigorous ball arithmetic; 2: zero-dependency Python 3.12 standard-library exact integer arithmetic `python3 -S`). Both share the moment-formula model with each other. Together with the Layer 4 moment-system derivations, their sign checks support `PieceInputs`. Sharded across 8 parallel CI jobs (`ci-witnesses.yml`). | **Verified externally (`ci-witnesses.yml` on release checkers; archived local transcript predates `k ≥ 5` guard); not yet inside Lean** |
| **4. Manuscript & moment derivations** (`notes/chord/FiniteMatching.pdf`, `notes/chord/paper/`) | Derivation from shifted set families to the moment inequalities (`BoundsInput` — reduced to `EnergyInput` + `ExteriorInput` — and the moment system inside `PieceInputs`), 3-row harmonic reduction (`ThreeExclusion`, `ThreePatterns.AtThree`), and correspondence between prose formulas, Python checkers, and `CertConclusion.Certificate.accepted`. | Independent human mathematical refereeing. | **External peer review pending** |

---

## Quick Verification

See [VERIFYING.md](VERIFYING.md) for the full audit and red-team guide.

### 1. Fast local audit (~1–3 minutes, Python 3.12 + C++17, no Lean required)

```sh
python3 -B tests/test_lean_scan.py
python3 -B scripts/lean_scan.py
python3 -B tests/test_leak_scan.py
python3 -B scripts/leak_scan.py
sha256sum -c --quiet meta/sources.sha256    # on older macOS: shasum -a 256 -c meta/sources.sha256
python3 -B scripts/witness_shards.py plan
./notes/chord/exact/run.sh basic
python3 -S notes/selector/entropy.py
./tools/build.sh && ./tools/emc test
```

### 2. Full Lean 4.34.1 proof core (from source + 6-root `--fresh` replay + full-env axiom audit)

```sh
bash ci/install-lean.sh ~/.cache/erdos1020-mathlib/mathlib4
python3 -u -B ci/verify-lean-core.py \
  --mathlib-root ~/.cache/erdos1020-mathlib/mathlib4 \
  --receipt /tmp/emc-lean-receipt.json
```

### 3. Palomar multi-kernel harness (Lean 4.37.1; Linux with `bubblewrap`, or macOS with `--macos-local`)

```sh
./verification/verify upstream
./verification/verify cases        # on Linux; add --macos-local on macOS
./verification/verify status       # exits 2 while FullSolution.lean is absent
```

### 4. All 6,383 external witnesses (GitHub Releases & Zenodo [`10.5281/zenodo.25459030`](https://doi.org/10.5281/zenodo.25459030))

The raw certificate files total **1.89 GB** (1.84 GB compressed) and are distributed outside Git as three split release archives on GitHub Release **`v1.0.0`** and Zenodo ([`10.5281/zenodo.25459030`](https://doi.org/10.5281/zenodo.25459030)) (`witnesses-four.tar.gz`, `witnesses-bulk.tar.gz`, `witnesses-star.tar.gz`), with every archive digest pinned in [`meta/witness-assets.json`](meta/witness-assets.json) and every per-file SHA-256 pinned in [`notes/chord/exact/cover.txt`](notes/chord/exact/cover.txt) and [`meta/witnesses.sha256`](meta/witnesses.sha256):

```sh
# Download all 3 split archives from GitHub Release v1.0.0
mkdir -p /tmp/emc-dl
gh release download v1.0.0 --repo rasmushjulskov/erdos-matching-conjecture \
  --pattern 'witnesses-*.tar.gz' --dir /tmp/emc-dl

# Verify archive byte sizes and SHA-256 digests against meta/witness-assets.json
python3 -B -c '
import hashlib, json
from pathlib import Path
assets = json.load(open("meta/witness-assets.json"))["assets"]
for g, m in assets.items():
    p = Path("/tmp/emc-dl") / m["filename"]
    assert p.stat().st_size == m["bytes"], f"size mismatch: {p}"
    assert hashlib.sha256(p.read_bytes()).hexdigest() == m["sha256"], f"sha256 mismatch: {p}"
    print("PASS archive:", m["filename"])
'

# Extract side by side into witnesses/{four,bulk,star}/
for f in /tmp/emc-dl/witnesses-*.tar.gz; do tar -xzf "$f"; done

# Verify all 6,383 per-file SHA-256 digests and run zero-dependency stdlib replay
python3 -S notes/chord/exact/record.py witnesses
sha256sum -c --quiet meta/witnesses.sha256  # or: shasum -a 256 -c meta/witnesses.sha256
./notes/chord/exact/run.sh all witnesses
```

---

## GitHub Actions CI

- [`.github/workflows/ci-verify.yml`](.github/workflows/ci-verify.yml) runs on every push, PR, and manual dispatch on GitHub-hosted `ubuntu-24.04`: lexical & privacy scanners + regression suites, SHA-256 source manifest, upstream DeepMind statement pin check, sandboxed Lean 4.37.1 multi-kernel Palomar checks (`lake comparator`, `leanchecker`, `con-ron`, `nanoda_bin` + negative controls), clean from-source Lean 4.34.1 build + 6-root `--fresh` replay covering all 110 modules + compiler-diagnostic `sorry` check + full-environment 3-axiom audit of every project declaration, zero-dependency stdlib exact arithmetic & entropy checks, and the C++17 oracle self-test suite.
- [`.github/workflows/ci-witnesses.yml`](.github/workflows/ci-witnesses.yml) runs on release publication or manual dispatch across **8 parallel `ubuntu-24.04` shards**, verifying archive digests/sizes/members, all 6,383 per-file SHA-256 hashes, clean + tamper negative controls in every shard, strict signs + domain coverage under **both** `python-flint`/Arb and pure-stdlib exact integer arithmetic, and exact per-shard + global receipt assembly against `cover.txt`. (The archived local transcript [`notes/spectra/chord-replayed.txt`](notes/spectra/chord-replayed.txt) records the pre-guard baseline dual replay before commit `936c2d0` added the defensive `k ≥ 5` guard in `bounds.py` and `exact/limits.py`; the authoritative post-guard release check is the `ci-witnesses.yml` run on the release commit.)

---

## Attribution, AI Disclosure & Licensing

- **Prior art:** The two-layer inequality `LS(k, r)` and its implication for the Erdős Matching Conjecture build on the reductions of Javi López ([`Javilop/erdos-1020-five-sets`](https://github.com/Javilop/erdos-1020-five-sets), [`Javilop/erdos-1020-six-sets`](https://github.com/Javilop/erdos-1020-six-sets)) and Open Math Agents ([`lefttosolve2/open-math-agents`](https://github.com/lefttosolve2/open-math-agents)); the disjoint averaging, reassignment, and entropy steps draw on Iarovikova et al. (`arXiv:2612.23446`, large $n$) and Ling (`arXiv:2612.27190`, $r+k \ge 2^{45}$), alongside classical results of Erdős–Gallai (1959), Erdős–Ko–Rado (1961), Erdős (1965), Kleitman (1968), Bollobás–Daykin–Erdős (1976), Frankl (2013, 2017), Frankl–Kupavskii (2019, 2022), and recent three-row preprints/formalizations by Bence-Muk (`arXiv:2612.17085`, `arXiv:2612.18564`) and `wispiANt`.
- **Use of AI tools:** AI coding and reasoning assistants (including models from the Claude, GPT, and Gemini families) were used extensively under the author's direction to explore proof strategies, search for and generate certificate witnesses, draft the Lean 4 formalization, build verification tooling, and draft the manuscript text. No part of the work has undergone independent peer review; all Lean modules are checked by the Lean 4 kernel and all 6,383 numerical certificates are checked by independent interval/ball-arithmetic verifiers, while the prose derivations linking the Lean hypotheses to the paper require human mathematical refereeing. Structured Palomar v0.4 metadata scoped specifically to the two elementary special cases (`k = 1` and `n = r*k - 1`) is recorded in [`verification/formalization.yaml`](verification/formalization.yaml).
- **Licenses:** Original software, Lean proofs, verification scripts, and CI workflows are licensed under the [MIT License](LICENSE). Original manuscript text, documentation, and certificate records are licensed under [CC BY 4.0](LICENSE-DATA). Third-party code (including 12 unchanged Lean modules from `wispiANt/lean-proofs`, statement definitions from `google-deepmind/formal-conjectures`, and the dependency lockfile from `PalomarRegistry/PalomarTemplate`, all under Apache-2.0) retains its original licenses; see [THIRD-PARTY-NOTICES.md](THIRD-PARTY-NOTICES.md).
