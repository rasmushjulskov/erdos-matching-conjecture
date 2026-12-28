# The compiled check of v2.0.0

> **This page is about v3.0.0 and its earlier versions, not about the current proof.** The recommended proof is v4.0.0. Start with the [README](README.md). Use the commands on this page in a clone of the [tag v3.0.0](https://github.com/rasmushjulskov/erdos-matching-conjecture/tree/v3.0.0).

**The complete proof does not need this page.** It has no computational premise. Its check is described in [proof/README.md](proof/README.md). This page keeps the earlier route, in which a compiled program evaluates the numerical part, as a separate check with other data.

Start with the [review guide](REVIEW.md). The target is a **kernel-checked implication** and **a separate execution** establishing its premise on concrete inputs. AI referees at Erdős Problem a Day [reviewed v2.0.0](https://erdosproblemaday.com/submission/cfk54v). They compiled the 553 modules of this route, replayed them with Lean's kernel and ran the sign test on all 6,061 entries. They also wrote [their own exact-integer checker](https://github.com/pw/erdosproblemaday-verification/tree/main/1020/hjulskov-matching-conjecture-computer-assisted). It found all 6,061 values strictly negative and the same smallest margin in each of the 30 groups. It takes the symbolic tables from the Lean definitions here. They read the classification but did not build it. No human has refereed the proof.

## Fresh clone to the result

Use Bash on a 64-bit Linux or macOS system with Git, curl, a C toolchain, Python 3.10 or later, and internet access for the pinned Lean and Mathlib dependencies. Python 3.12 is a convenient choice. The direct run uses the Python standard library. It does not need a numerical optimizer or a Python package installation. Keep assertions enabled.

**Resources.** Allow 4–8 hours on a recent machine with one worker after dependency installation. This is a planning estimate. An earlier original-input direct run with checked imports took 10,247 seconds. An original-input grouped run with a fresh project build took 13,614 seconds. Neither time measures a fresh compact run on this checkout. The default budget is 12,000 MB per Lean process. The Linux example uses one worker and an 8,000 MB limit per Lean process. We chose this limit from measured Linux resident memory peaks of 5,936 MB for an original-input direct run and 6,706 MB for the statement comparison. The 8,000 MB setting itself has not been tested. Plan for 16–24 GiB RAM and 25–35 GB of free disk including downloads, the checkout, temporary files and caches. Actual memory and time depend on the machine. The compact ZIP expands to about 385 MB before factor reconstruction. The numerical runner loads roughly 2 GB of reconstructed data.

**Files.** Extract `finite-matching-review.zip` from the [v2.0.0 release](https://github.com/rasmushjulskov/erdos-matching-conjecture/releases/tag/v2.0.0) and enter `matching-review-kit/`. Alternatively, download just `erdos-matching-conjecture.bundle` and `finite-matching-compact.zip` into one directory. Keep the ZIP outside the clone. The [archive manifest](meta/verification-assets.json) pins it to 340,634,155 bytes and SHA-256

```text
57271e1469cb249217e788bb526aa62dcb19bca3a518f24a9297bd32a97d7682
```

### Linux source rebuild and full compact check

Run the following in Bash from the writable directory containing the bundle and compact ZIP. Keep the compact ZIP intact. The bundle carries its own branch and does not require the corresponding branch on GitHub. Compare the printed revision with the release notes or the kit’s `START-HERE.md`. A source-only ZIP lacks the Git identity required for the strict transcript comparison. On macOS or a larger host, set `LEAN_MEM_MB=12000` in the export line.

```bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1 LEAN_NUM_THREADS=1 LEAN_JOBS=1 LEAN_MEM_MB=8000
export PATH="$HOME/.elan/bin:$PATH"
assets="$PWD"
archive="$assets/finite-matching-compact.zip"
nice -n 15 git clone --no-tags --branch review/verification-update \
  "$assets/erdos-matching-conjecture.bundle" matching-review
cd matching-review
git rev-parse HEAD
nice -n 15 python3 -B -S scripts/check_release.py "$archive"
deps=$(mktemp -d "$assets/matching-deps.XXXXXXXX")
mathlib="$deps/mathlib4"
export TMPDIR="$deps"
nice -n 15 bash ci/install-lean.sh "$mathlib"
nice -n 15 ./scripts/review.sh "$archive" "$mathlib"
```

This is a source rebuild of the project. The run sets `CHORD_FRESH=1` in the review script and builds all 553 verifier imports without using cached project objects. The installer uses a dedicated Mathlib checkout and installs elan if absent. It checks the Lean version and commit, Mathlib commit and the required module files. It downloads prebuilt Mathlib dependencies from the official cache. It never needs a prebuilt project object. The installation can be retained for later checks. Use a new directory for the first install.

The [review script](scripts/review.sh) checks the source inventory, Lean scan, domain keys, archive, theorem links and dependency pins. It prints a temporary directory for `revision.txt`, `build.log` and `direct.txt`. With the commands above, this directory is under `$deps`, outside the clone. Retain the three files. The direct command keeps its output until completion. Progress during the build goes into `build.log`. To stop after the input checks, run `./scripts/review.sh --preflight "$archive" "$mathlib"` instead. A preflight performs no sign computation.

**Success requires exit status zero.** Expect the build log to end with a report of 553 modules built and replayed, zero reused. The direct transcript consists of a `SOURCE` record, a `KERNEL` record, these two lines and a final `RECHECK` digest.

```text
BEGIN verify 6061 keys
PASS verify w = true
```

The final comparison checks the header against the clean Git revision, live driver digest, archive, fresh mode, Lean commit, 553-file manifest and individual pins for 16 selected modules. It checks the exact two-line result and transcript checksum. A checksum detects accidental changes. It cannot authenticate a report against fabrication or establish mathematical truth. Run the program yourself. If a command fails or a report is incomplete, keep both logs and do not infer a numerical result.

## What the direct command does

The operative part of the script is equivalent to the following, from the clean clone and with the variables above. **This reruns the full computation.**

```bash
export CHORD_FRESH=1
ulimit -S -s 65520 2>/dev/null || true
out=$(mktemp -d)
python3 -B -S ci/with-lean.py "$mathlib" \
  ./notes/chord/compact.sh "$archive" --direct \
  >"$out/direct.txt" 2>"$out/build.log"
python3 -B -S scripts/check_release.py "$archive" --log "$out/direct.txt"
```

1. [`compact.py`](notes/chord/exact/compact.py) reconstructs candidate free weights and factors. It can use floating point because the integer verifier checks the resulting bytes anew. The same mathematical implication holds for **any** input bytes.
2. [`native.sh`](notes/chord/readback/native.sh) invokes the isolated incremental builder with `--fresh`. This skips project cache reads and writes. The builder checks dependencies, elaborates the 553 project modules ending in `Erdos1020General.DyadStatement` and replays declarations in the kernel. The Mathlib and toolchain dependencies remain trusted. [`compiled.sh`](notes/chord/readback/compiled.sh) builds the arithmetic library from the same source snapshot.
3. [`CheckSigns.direct`](notes/chord/readback/CheckSigns.lean#L74) reads one value for each distinct key in the Lean lists. It rejects duplicates and requires 6,061 keys. It supplies empty bytes elsewhere to obtain a total function $w$ and calls [`Dyad.verify`](src/Erdos1020General/DyadRoster.lean#L86) once. The result depends on the compiler, Lean runtime and arithmetic primitives, operating system and hardware.
4. In the proof, [`Dyad.verify_passed`](src/Erdos1020General/DyadExclude.lean#L24) and [`Dyad.Passed.complete`](src/Erdos1020General/DyadTheorem.lean#L11) give [`Slice.AnalyticInput`](src/Erdos1020General/ChordConclusion.lean#L15). [`Dyad.problem`](src/Erdos1020General/DyadStatement.lean#L56) derives the [public proposition](src/Erdos1020General/DyadStatement.lean#L36). [`Rigidity.classified`](src/Erdos1020General/PairAll.lean#L105) handles maximizers. The bound and both equality statements in the [paper corollaries](src/Erdos1020General/PaperStatements.lean) have the same numerical premise. Their supporting modules are part of the larger audit below.

### Which numbers count?

The original checks have [6,383 entries](notes/chord/exact/cover.txt) for $k\ge4$ and [488](notes/chord/exact/triples.txt) for $k=3$. The theorem [`Slice.Traces.Pencil.below_high`](src/Erdos1020General/PencilComplete.lean#L32) eliminates the high region, accounting for 781 and 29 entries respectively. The remaining 6,061 keys form 30 groups. The [saved list](notes/spectra/chord-roster.txt) is checked against the original domain headers. The direct run enumerates the proved Lean lists. No further analytic shortcut changes this count.

[Earlier run records](meta/observed-runs.json) contain excerpts, input and source digests, and SHA-256 values for the original transcripts. Both direct runs reused checked imports. The [group minima](notes/spectra/chord-groups.txt) are from a different, fresh run on the original factors. These records describe earlier builds of the same 553 project sources and `CheckSigns.lean`. This distribution uses portable toolchain paths and a separate default cache location. It retains the original public $k\ge5$ guards on sharper variance estimates in the optional Python readers, and ships fewer support files. These guards are outside the compact expansion and Lean sign test. The distribution's own driver digest and Git revision must be recorded in a new run. Neither excerpts nor group minima can pass the strict direct comparison.

### Optional checks on the compact input

The [expansion index](meta/compact-payload.sha256) gives the observed SHA-256 of every file, including its initial scale byte, on one macOS arm64 system. The following diagnostic needs about 2 GB of extra disk space.

```bash
raw=$(mktemp -d)
python3 -B -S notes/chord/exact/compact.py expand "$archive" "$raw/data"
python3 -B -S scripts/check_release.py --payload "$raw/data"
```

The reference expansion has 6,061 files and 1,851,186,365 bytes. Differences in floating-point reconstruction can change this comparison. The executable checks the actual bytes it receives. Matching hashes alone give no sign result.

For a small cross-check run `python3 -B -S notes/chord/exact/compact.py verify "$archive" --sample`. It evaluates 43 keys across all 30 groups using Python integers. The [Lean](src/Erdos1020General/DyadOps.lean) and [Python](notes/chord/exact/dyadic.py) readers compute their own enclosures. For example, Lean uses Newton iteration to choose a polynomial reciprocal and Python uses a coefficient recurrence. Both check residuals. Compare the keys and strict signs. The reported rational margins can differ even on identical input bytes. A sample omits 6,018 keys and never establishes the direct premise.

### Optional alternative with original factors

Use both original ZIPs listed in [the manifest](meta/verification-assets.json). This avoids compact reconstruction. With the same environment as above, the following commands perform a separate full run.

```bash
main="$assets/finite-matching-witnesses.zip"
three="$assets/finite-matching-three.zip"
python3 -B -S scripts/check_release.py --original "$main" "$three"
export CHORD_FRESH=1
ulimit -S -s 65520 2>/dev/null || true
out=$(mktemp -d)
python3 -B -S ci/with-lean.py "$mathlib" \
  ./notes/chord/signs.sh "$main" "$three" --direct \
  >"$out/direct.txt" 2>"$out/build.log"
python3 -B -S scripts/check_release.py --original "$main" "$three" --log "$out/direct.txt"
```

For diagnostics, omitting `--direct` runs separate groups and prints the smallest margin in each. Validate the resulting transcript with `python3 -B -S notes/chord/readback/logcheck.py "$out/direct.txt"` if the output was saved under that name. `--sample` only tests a subset and `--list` only enumerates keys. None of these modes produces a direct result.

## Audit the entire mathematical source

The separate [core audit](ci/verify-lean-core.py) covers **637 modules**, including the reader-facing corollaries, the equivalence for per-piece witnesses, the small example and full equality classification. It takes additional hours. It can run without any witness ZIP.

```bash
out=$(mktemp -d)
ulimit -S -s 65520 2>/dev/null || true
python3 -u -B ci/verify-lean-core.py --mathlib-root "$mathlib" \
    --memory-mb 12000 --receipt "$out/core.json"
```

This builds outside the checkout, checks compiler diagnostics, replays each module, runs `leanchecker --fresh` on the three roots, prints dependencies for 84 named declarations and audits every project declaration with `Lean.collectAxioms`. Inspect the roots, module counts, hashes, axiom sets and timings in the receipt. The [saved axiom report](notes/spectra/chord-axioms.txt) used previously checked imports and includes 23,506 declarations. Its allowed set is `propext`, `Classical.choice` and `Quot.sound`. A premise in the type of a theorem will not appear as an extra axiom. Always inspect the statement as well.

The [lexical scanner](scripts/lean_scan.py) covers `src/` and `verification/`. It pins five exact files and token positions separately from the module manifest. Two use `impossible` as a theorem name. [`code_refl`](src/Erdos1020General/CodeReflexive.lean) and [`scan_rows`](src/Erdos1020General/CodeScanProof.lean) construct proof terms. [`affine_cost`](src/Erdos1020General/SectionAffine.lean) expands to tactics. Review these implementations directly. Changed hashes or token matches fail the scan. The I/O runners and statement comparison in `notes/` are separate programs outside this proof-source scan.

## Compare the conjecture statement

The [pinned Formal Conjectures file](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/1020.lean) quantifies over $r\ge3$, $k>0$, $n\ge rk-1$. The [comparison driver](notes/chord/upstream/compare.py) checks six upstream file digests and one Mathlib source digest. It replaces the umbrella import `FormalConjecturesUtil` with `Hypergraph.Finite` and `Attributes.Basic` under Lean 4.34.1. This comparison is specific to those inputs. It does not build the entire upstream repository.

On a clean setup, the comparison first rebuilds the 553 project modules. The review run uses `--fresh` and leaves no project cache entries to reuse, even with the same memory limit. The rebuild and comparison took 66 minutes in total on a 15 GB Linux host with a 12,000 MB limit. The comparison failed at 6,000 MB. The command below sets its own limit because `upstream.sh` defaults to 4,000 MB. In a new shell, set `mathlib` to the path of the pinned Mathlib checkout from the review run.

```bash
up=$(mktemp -d)
git init -q "$up"
git -C "$up" fetch --depth 1 https://github.com/google-deepmind/formal-conjectures.git \
  9097e2f90e66d2f6244209cb1c07f7120d17ec53
git -C "$up" checkout --detach FETCH_HEAD
LEAN_MEM_MB=8000 python3 -B -S ci/with-lean.py "$mathlib" \
  ./notes/chord/upstream.sh "$up" --mathlib "$mathlib"
```

This command uses a separately cacheable project build. An upstream `sorry` warning is expected when reading the conjecture. [`Statement.lean`](notes/chord/upstream/Statement.lean) copies only the theorem's **type** and three definition bodies into a separate namespace, checks the shared constants and proves four equalities by reflexivity. It then derives `FC9097.confirm` with the Boolean premise. Compare with the [expected transcript](notes/spectra/chord-upstream.txt), including the check of 44 shared constants and `replaying Statement`. No proof of the upstream conjecture is imported.

The [separate harness](verification/README.md) uses Lean 4.37.1 and another pin. Its tests cover $k=1$ and $n=rk-1$. `./verification/verify status` exits with status 2 while the unconditional full target is absent.

## Further checks

Run the privacy and manifest scanner before creating build directories or virtual environments inside the checkout. The following commands need no witness data.

```bash
python3 -B tests/test_leak_scan.py
python3 -B tests/test_lean_scan.py
python3 -B -S tests/test_check_release.py
python3 -B -S tests/test_theorems.py
python3 -B -S tests/test_reader_guards.py
python3 -B -S scripts/leak_scan.py
python3 -B -S scripts/lean_scan.py
python3 -B -S scripts/check_release.py
python3 -B -S notes/chord/readback/logcheck.py notes/spectra/chord-roster.txt --list
python3 -B -S notes/chord/readback/logcheck.py notes/spectra/chord-groups.txt
python3 -B -S notes/selector/clique.py
./notes/chord/exact/run.sh basic
```

The [supplementary replay notes](notes/chord/REPLAY.md) cover the original seven regions, alternative arithmetic, small set calculations and manuscript builds. For a potential error, record the first unsupported implication or the failing command, its revision, the archive digests and the logs.
