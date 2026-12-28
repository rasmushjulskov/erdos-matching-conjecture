# Erdős 1020 · standalone multi-kernel verification harness

> **This page is about v3.0.0 and its earlier versions, not about the current proof.** The recommended proof is v4.0.0. Start with the [README](../README.md). Use the commands on this page in a clone of the [tag v3.0.0](https://github.com/rasmushjulskov/erdos-matching-conjecture/tree/v3.0.0).

**Two special cases only.** The full conjecture has no unconditional proof in this harness.
See [local results](STATUS.md), [the separate full target](full/README.md) and
[Palomar compatibility & submission notes](RELEASE.md). Nothing here has been submitted to or endorsed by the Palomar Registry, and no independent human review has taken place.

Let `f n r k` be the largest size of a family of distinct `r`-subsets of `Fin n` with
no `k` pairwise disjoint members. The [pinned DeepMind statement](https://github.com/google-deepmind/formal-conjectures/blob/eba4bb653e77d345ced35adab1a25d20ca460701/FormalConjectures/ErdosProblems/1020.lean#L73-L76)
asks for the following equality when `3 ≤ r`, `0 < k` and `r * k - 1 ≤ n`.

```lean
f n r k = max ((r * k - 1).choose r)
  (n.choose r - (n - k + 1).choose r)
```

[Solution.lean](Solution.lean) proves two specializations of this equality.

| Declaration in `Erdos1020` | Range | Proof |
|---|---|---|
| `erdos_1020_one` | `r ≥ 3`, `k = 1`, every `n ≥ r - 1` | A single edge is a matching. Every admissible family is empty. The bound is zero because `r - 1 < r` and `n - 1 + 1 = n`. |
| `erdos_1020_boundary` | `r ≥ 3`, `k > 0`, `n = r * k - 1` | A matching would use `r * k` vertices. The complete family is admissible and has size `n.choose r`, the first term of the maximum. |

Both proofs use ordinary Lean terms and Mathlib lemmas. The only reported axioms
are `propext`, `Classical.choice` and `Quot.sound`. No research module, numerical
witness, solver output or upstream open theorem enters the proofs.

## Reproduce

Run from this directory. The project is independent of the enclosing checkout
except for the optional `snapshot` command. Use Git, Python 3.11 or later, and
Lean 4.37.1 via Elan or the matching release binaries. Use LF line endings.
Initial dependency resolution requires HTTPS access to public Git repositories.
The faster mode also uses the public Mathlib cache.

For an offline check of the records, run `python3 -m unittest -v test_verification`.
This compares the current staged files with the saved digests and checks the
recorded Linux verdicts. The following commands run the actual proof check.

**Linux** needs a non-root account, bubblewrap and working user namespaces.
For the strongest local check, start Comparator with no pre-existing `.lake`
and compile the imported dependency closure from source.

```sh
./verify cases --from-source
```

For a faster check, `./verify cases` starts in an empty project and fetches the
targeted public Mathlib cache before Comparator. Both Linux modes require an
affirmative sandbox report. Neither falls back to unsandboxed execution.

**Apple Silicon** can run the Linux check in a disposable local Debian VM.

```sh
./linux/run-vm --from-source
```

The [VM script](linux/run-vm) downloads a checksum-pinned Lima 2.3.1 and Lean
Linux arm64 release. It uses [a digest-pinned Debian 13 image](linux/debian.yaml),
one virtual CPU, 4 GiB RAM and a 22 GiB sparse disk. It mounts no host directories,
forwards no SSH agent and installs packages only in the guest. The listed
project files travel through a local guest shell. The script saves reports in
`build/linux.*/` and removes the temporary VM on exit. Lima can cache the public
base image. The Debian package repositories can change. If the dated image is
retired, use the native Linux command or review a replacement image and digest.

**Native macOS** can run a quicker diagnostic on trusted sources only.

```sh
./verify cases --macos-local
```

This explicitly disables Comparator's Linux sandbox. It runs Lean and con-ron
inside Comparator, then uses a separate single-threaded NanoDa replay. On Linux
all three run inside Comparator and again on a direct export. Both modes also
replay the proof modules with `leanchecker -v`. The runner sets low priority,
`LEAN_NUM_THREADS=1`, `LEAN_MEM_MB=4000` and project Lean arguments `-j1 -M4000`.
Linux pins the runner and its children to one CPU.

### Smaller checks

| Command | What it establishes |
|---|---|
| `./verify upstream` | Reads only pinned public files over HTTPS. Checks hashes, three definition bodies and the exact theorem header. |
| `python3 check_compat.py` | With Lean 4.34.1 also installed, rebuilds the unchanged proofs against DeepMind's original hypergraph modules and replays five modules. |
| `./verify snapshot` | Original-worktree-only check: reads six Git blob IDs in the development snapshot history (absent from this standalone release tree). No Lean compilation or network access. |
| `python3 -m unittest -v test_verification` | Offline tests of staging, scope, source pins, configuration, rejection reasons and stale reports. |
| `./verify stage cases` | Generates the readable case project under `build/stage-cases-*/project`. No verdict. |
| `./verify stage full` | Generates the exact full Challenge. Its default build requires the missing `FullSolution`. |
| `./verify full` | Exits 2 while the full proof is absent. A future candidate must pass its own Comparator run. |
| `./verify status` | Lists the unresolved full-proof obligations and exits 2. Never derives a verdict from earlier results. |
| [Metadata check](RELEASE.md#inspect-the-harness-metadata-locally) | Uses selected pinned Palomar validators locally. Exits 2 because this standalone subdirectory has no separate licence file at its own root (the MIT `LICENSE` lives at the parent repository root). |

For a quick Lean-only iteration, run `LEAN_NUM_THREADS=1 LEAN_MEM_MB=4000 nice -n 15 lake build`.
This builds only the two proved cases. Python drives the reproducible comparison.

## What gets checked

1. [pins.json](pins.json) fixes the public source bytes, exact Lean commit,
   Mathlib revision and local statement inputs. [The manifest](lake-manifest.json)
   locks all nine Git dependencies. The runner checks their revisions and tracked
   changes, and compares Mathlib's own toolchain file to the selected one.
2. The runner checks that [the case headers](statement.lean.in) are literal
   specializations of [the full header](full/statement.lean.in). It combines the
   selected headers and [three concrete definitions](MatchingSpec.lean) into
   a standalone Challenge with three Mathlib imports. Deliberate holes exist
   only in generated statements under ignored `build/`. The proof imports
   `MatchingSpec` and never imports either Challenge.
3. [comparator.json](comparator.json) lists both theorems. `definition_names`
   stays empty because no definition is a hole. Comparator also follows
   constants used by the theorem types. Only a temporary verifier configuration
   adds external kernels. Each kernel must first accept a small valid export
   and reject the same export with a proposition in place of its proof.
4. The gate checks explicit success at every build, export, comparison, axiom
   and requested kernel step. It independently reads `#print axioms` for both
   results and replays the same named proof export through Lean, con-ron and
   NanoDa. A checker that declined, crashed or skipped its task cannot pass.
5. Five separate builds must compile and export before being rejected.
   They weaken equality to an upper bound, add `n ≤ 10`, use a custom axiom,
   rename the singleton case to the full theorem, or replace `f` with the claimed
   answer on the proof side so that both proofs reduce to `rfl`. Only the
   expected diagnostic at the expected step counts as a rejection.

A successful run writes a fresh `build/<target>-*/result.json` with input,
runner and raw Comparator report hashes. Its `evidence/` directory holds the
raw reports. The VM copies them alongside its result on the host. The
temporary dependency tree is removed after success unless `--keep-build` is set.
A case success never supplies evidence for the full gate. The small saved
[reports](evidence/) document historical runs and are never trusted by a gate.

To refresh these records after an intentional change, first review the source
and dependency pins. Run both platform checks and compare their input and
export hashes. Preserve the fresh `result.json` files as `evidence/linux.json`
and `evidence/macos.json`, along with the six unmodified Linux Comparator
JSON reports in `evidence/comparator/`. The compatibility and metadata commands
write their JSON reports to stdout. Confirm their exit codes before replacing
`evidence/upstream.json` or `evidence/draft.json`. Rerun the offline tests.
