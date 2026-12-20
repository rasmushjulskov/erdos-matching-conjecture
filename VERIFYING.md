# Independent Verification & Red-Team Guide

This guide is for an external mathematician or formal-methods auditor trying to **debunk, audit, or independently reproduce** this proof candidate for the Erdős Matching Conjecture (Erdős Problem #1020).

Every layer below shrinks the trusted computing base, starting with fast offline checks and progressing to full from-source Lean replay, multi-kernel verification, and complete 6,383-witness replay.

---

## 1. Fast Integrity & Anti-Cheat Audit (~2 minutes, no Lean required)

Requires Python 3.12+ and a C++17 compiler (`c++`):

```sh
# 1. Strict lexical Lean scanner + 90+ bypass PoC regression tests
#    (0 sorry, 0 axiom, 0 native_decide, 0 include_str, 0 opaque, 0 custom macros/elabs)
python3 -B tests/test_lean_scan.py
python3 -B scripts/lean_scan.py

# 2. Privacy, secret, oversized-binary & SHA-256 source manifest verification
python3 -B tests/test_leak_scan.py
python3 -B scripts/leak_scan.py
sha256sum -c --quiet meta/sources.sha256    # on older macOS: shasum -a 256 -c meta/sources.sha256

# 3. Verify 8-shard partition covers 100% of notes/chord/exact/cover.txt (6,383 pieces)
python3 -B scripts/witness_shards.py plan

# 4. Zero-dependency stdlib exact checks:
#    - paper table audit (notes/chord/paper/audit_paper.py)
#    - scalar inequality checks (notes/chord/audit_scalar.py)
#    - 6,383-domain cover reconstruction & exact equality against Cert*.lean literals
#    - 25,585 rational one-slot Gram checks (3 <= d <= r <= 36)
#    - complete 3-row exact certificate (1,170 intervals + 3,256 dyadic rectangles)
#    - selector entropy bounds across all 305 rectangles
./notes/chord/exact/run.sh basic
python3 -S notes/selector/entropy.py

# 5. Build and self-test C++17 oracle (15 unittest checks) + spot-check direct set-family identities
./tools/build.sh && ./tools/emc test
python3 -S notes/chord/direct/run.py 4 3 0 medium
```

---

## 2. Inspecting the Exact Hypotheses Assumed by Lean (Lean 4.34.1 Proof Core)

Start at [src/Erdos1020General/ChordConclusion.lean](src/Erdos1020General/ChordConclusion.lean), [src/Erdos1020General/CertRegions.lean](src/Erdos1020General/CertRegions.lean), and [src/Erdos1020General/CliqueGap.lean](src/Erdos1020General/CliqueGap.lean):

- `ChordConclusion.AnalyticInput` states the single local obstruction hypothesis on $kr - 1$ labels from which Lean proves `AnalyticInput.matching`, `AnalyticInput.sizes`, and `AnalyticInput.equality`.
- `CertRegions.by_pieces` splits `AnalyticInput` into four explicit inputs:
  1. `ThreeExclusion` ($k = 3$ base inequality),
  2. `ThreePatterns.AtThree` ($k = 3$ rigidity),
  3. `BoundsInput` (the 6 `Window` bounds for $k \ge 4, r \ge 3$, which `CliqueGap.gap_windows` already reduces to `EnergyInput` + `ExteriorInput`),
  4. `PieceInputs` (the 6,383 domain-level contradictions — discharging this requires (a) the set-family-to-moment derivation in the manuscript, (b) the 6,383 strict sign checks run by the external arithmetic verifiers, and (c) the unformalized link from the Python checkers' enclosures to `CertConclusion.Certificate.accepted`).
- `CertAtlas.plan_valid` and `CertAtlas.size` prove inside Lean's kernel that the 6,383 literal domain definitions cover every $(k, r)$ with $k \ge 4, r \ge 3$ across all 7 moment regions.
- `CertConclusion.exclude` proves inside Lean's kernel that any strictly negative certificate rules out a Gram/SOS decomposition.

To rebuild all 110 Lean 4.34.1 modules from scratch, check compiler diagnostics for `sorry`, replay every module individually, run empty-environment `leanchecker --fresh` on all 6 roots (verified to transitively cover all 110 modules), and audit **every** declaration across all 110 modules plus all 17 headline theorems against `[propext, Classical.choice, Quot.sound]`:

```sh
bash ci/install-lean.sh ~/.cache/erdos1020-mathlib/mathlib4
python3 -u -B ci/verify-lean-core.py \
  --mathlib-root ~/.cache/erdos1020-mathlib/mathlib4 \
  --receipt /tmp/emc-lean-receipt.json
```

---

## 3. Palomar Multi-Kernel & Adversarial Negative Controls (`verification/`, Lean 4.37.1)

**Note:** This harness is not submitted to or endorsed by the Palomar Registry; it verifies the two elementary special cases (`k = 1` and `n = r*k - 1`) and keeps the full unconditional target `Erdos1020.erdos_1020` truthfully open.

On Linux with `bubblewrap` and Lean `4.37.1` installed (or macOS with `--macos-local`):

```sh
python3 -B verification/test_verification.py
./verification/verify upstream
./verification/verify cases        # add --macos-local on macOS
./verification/verify status       # MUST exit 2 while FullSolution.lean is absent
```

What this verifies:
- Exact match of the **three definition bodies** (`Finset.HasHypergraphMatching`, `Hypergraph.extremalNumber`, `Erdos1020.f`) in `MatchingSpec.lean` and the **full theorem header** in `full/statement.lean.in` against pinned `google-deepmind/formal-conjectures` commit `eba4bb653e77d345ced35adab1a25d20ca460701`.
- Valid and deliberately **ill-typed** proof exports against three independent kernels (`leanchecker`, `con-ron`, `nanoda_bin`) — proving none of the checkers rubber-stamps invalid exports.
- Sandboxed `lake comparator` acceptance on `k = 1` and `n = r*k - 1`, and **mandatory rejection** at exact expected phases for: weaker conclusion, extra hypothesis, forbidden axiom, redefined `f`, and a special case renamed as `Erdos1020.erdos_1020`.

---

## 4. Full Replay of All 6,383 External Witnesses

Download `witnesses-four.tar.gz`, `witnesses-bulk.tar.gz`, and `witnesses-star.tar.gz` from GitHub Release **`v1.0.0`** or Zenodo ([`10.5281/zenodo.25459030`](https://doi.org/10.5281/zenodo.25459030)), verify their byte sizes and SHA-256 digests against [`meta/witness-assets.json`](meta/witness-assets.json), and extract them into `witnesses/`:

```sh
# 1. Download from GitHub Release v1.0.0
mkdir -p /tmp/emc-dl
gh release download v1.0.0 --repo rasmushjulskov/erdos-matching-conjecture \
  --pattern 'witnesses-*.tar.gz' --dir /tmp/emc-dl

# 2. Authenticate archive sizes & SHA-256 digests against meta/witness-assets.json
python3 -B -c '
import hashlib, json
from pathlib import Path
assets = json.load(open("meta/witness-assets.json"))["assets"]
for g, m in assets.items():
    p = Path("/tmp/emc-dl") / m["filename"]
    assert p.stat().st_size == m["bytes"], f"size mismatch: {p}"
    assert hashlib.sha256(p.read_bytes()).hexdigest() == m["sha256"], f"sha256 mismatch: {p}"
    print("PASS archive:", m["filename"], m["sha256"])
'

# 3. Inspect layout (each archive unpacks under witnesses/<group>/<region>/*.wtn) and extract
for f in /tmp/emc-dl/witnesses-*.tar.gz; do
  tar -tzf "$f" | head -n 3
  tar -xzf "$f"
done

# 4. Verify all 6,383 per-file SHA-256 digests and headers against cover.txt
python3 -S notes/chord/exact/record.py witnesses
sha256sum -c --quiet meta/witnesses.sha256  # on older macOS: shasum -a 256 -c meta/witnesses.sha256

# 5. Verify one shard (includes automatic unmodified + tamper negative control)
python3 -u -B scripts/witness_shards.py verify-shard \
  --shard four \
  --witnesses witnesses \
  --mode stdlib \
  --out /tmp/receipt-four.json

# 6. Or verify all 6,383 witnesses with pure Python stdlib (no third-party packages, ~70-80 min single-core)
./notes/chord/exact/run.sh all witnesses
```

You can also trigger [`.github/workflows/ci-witnesses.yml`](.github/workflows/ci-witnesses.yml) on GitHub Actions to run all 8 shards in parallel on clean `ubuntu-24.04` runners under both `python-flint`/Arb (160-bit rigorous ball arithmetic) and pure-stdlib exact integer arithmetic.

---

## 5. Highest-Leverage Places for a Skeptical Referee to Attack

If you are trying to break this proof candidate, focus on the exact seam that is **not yet inside Lean**:

1. **Moment-formula correspondence:** Independently derive each inequality in Sections 4–9 of `notes/chord/FiniteMatching.pdf` from admissible shifted set families, and compare every coefficient against `notes/chord/model.py`, `notes/chord/marked.py`, `notes/chord/bounds.py`, and `notes/chord/exact/limits.py` (cross-checked on small concrete families by `notes/chord/direct/run.py` and `notes/chord/audit_exact.py`).
2. **Three-row base (Appendix A):** Independently check the 15 score types, exchange inequality, and 6×6 Schur reduction in `notes/slice-exchange/THREE.md`, `notes/chord/exact/three_low.py`, and `notes/chord/exact/three_high.py`.
3. **Full witness regeneration:** Re-run the solver-based generator from scratch (`SAVE=1 ./notes/chord/replay.sh all`) to confirm that fresh witnesses can be produced and re-verified without relying on archived `.wtn` files.
4. **Prose-to-Lean correspondence:** Compare the theorem statements in `notes/chord/paper/` against `src/Erdos1020General/ChordConclusion.lean` and `verification/full/statement.lean.in`.

If you find any discrepancy, please open an issue with the exact Git commit SHA, file/line reference, and minimal reproducing command or counterexample.
