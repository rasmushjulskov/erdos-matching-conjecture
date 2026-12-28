# The proof without a computational premise

> **This page is about v3.0.0 and its earlier versions, not about the current proof.** The recommended proof is v4.0.0. Start with the [README](../README.md). Use the commands on this page in a clone of the [tag v3.0.0](https://github.com/rasmushjulskov/erdos-matching-conjecture/tree/v3.0.0).

[`Statements.lean`](Statements.lean) states the results in full: the value of $f(n,r,k)$ in Problem 1020, the same value at every rank, and the families that attain it. None of them has a hypothesis beyond the ranges of $n,r,k$ and, for the families, that the members are $r$-sets. The Lean kernel checks every step, including the numerical part that v2.0.0 left to a compiled program. The proof is computer-assisted, and no human has refereed it.

## How it is stored

| Place | Contents |
| --- | --- |
| [`src/`](../src) | The modules of v2.0.0 that the proof uses, unchanged |
| `proof/src/` | The other new modules, each up to 100 KB |
| Release archives `erdos-1020-proof-*.tar.xz` | Modules over 100 KB and the generated `SignWitness` modules, mostly integer data for one sign each |
| `meta/full/modules.tsv` | Every module with SHA-256, length, imports and the job that checks it |
| `meta/full/plan.json` | The jobs, the archive digests and the digest of the module list |
| `meta/full/mathlib-objects.tsv` | The pinned SHA-256 of every compiled library file |

The proof has 11,179 project modules and 1,670,955 declarations. They cover 2,769 separate signs. The Python programs that found the numbers are not part of the proof. A wrong number makes a module fail.

## What the check does

The [workflow](../.github/workflows/ci-full-proof.yml) runs on GitHub's own machines, in 20 jobs because one job may last six hours at most. A short job before them checks the plan.

1. Each job takes its sources from Git and from its own archive, and compares every file with the pinned SHA-256. It refuses `sorry`, `axiom`, `opaque`, `native_decide` and similar words, unknown attributes and Lean's meta language. The few files with a reviewed exception are named in `ci/full/sources.py` and `scripts/lean_scan.py`.
2. It compares every compiled file of Mathlib and of Lean's own library with a pinned SHA-256. Then it compiles each module from source with Lean 4.34.1 and replays it with `leanchecker`, in a new process and with the objects of the earlier jobs of the same run as imports. No project object comes from outside the run.
3. The last job compares all receipts: every module was checked exactly once, every job used the same objects, and all jobs used the same Lean version and the same compiled Mathlib.
4. It then loads all modules together, checks that none declares an axiom or an opaque constant, and that the theorem has no hypothesis and depends only on `propext`, `Classical.choice` and `Quot.sound`.
5. It compiles `Statements.lean`, copies the official statement and its three definitions from the pinned [Formal Conjectures file](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/1020.lean), and proves exactly that statement.

## What remains to be trusted

- The Lean 4.34.1 kernel, including its built-in integer arithmetic, and the machine.
- The compiled files of Mathlib and of Lean's own library. This check imports them and does not replay them. Lean reads the axiom list of a library theorem from them.
- The receipts of the jobs. A receipt is a job's own statement of what it ran. SHA-256 links the receipts and the files.
- That the statement says what the problem asks. Read `Statements.lean` and the definitions it names.
- The scripts in `ci/full/`, which choose what is compiled and compare the results.
- For the link to Formal Conjectures, the copy of the official statement made by [`Statement.lean`](../notes/chord/upstream/Statement.lean). This step uses the installed Mathlib tree.
- `leanchecker` replays each module over its imports. A single replay of the whole proof in one process (`--fresh`) needs more memory and time than these machines have, and was not done. [NanoDa](https://github.com/ammkrn/nanoda_lib) 0.4.31, a kernel written independently in Rust, also checked the value for $r\ge3$ with every declaration it uses, including those from Mathlib. These 1,652,912 declarations were exported in 424 pages and checked in 3,700 pieces. A theorem proved in another piece enters as an assumption. Two readers confirmed that each assumption has a proof in an earlier piece. No piece was refused. This check ran on the author's machines, and the workflow on GitHub does not repeat it. It does not cover ranks 1 and 2, the classification or the link to Formal Conjectures. It relies on NanoDa, the export from Lean and the programs that compare the pieces. See the [results and code](../notes/chord/split-kernel/full/RESULTS.md).

## Run it yourself

The jobs also run on one computer. Run the commands from the root of a Git clone of the tag `v3.0.0`. Use Linux or macOS with 32 GB of memory and 100 GB of free disk. The whole proof takes about 75 CPU hours. You need Python 3.11 or later. The archives take about 4 GB. The command below downloads them with the GitHub CLI, which must be logged in. You can also download them from the release page into `$work/archives`.

```bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
ulimit -S -s 65520 2>/dev/null || true   # Lean needs a large stack
work=/path/to/a/new/folder   # on a disk with 100 GB free
mkdir "$work"
bash ci/install-lean.sh "$work/mathlib4"
gh release download v3.0.0 --repo rasmushjulskov/erdos-matching-conjecture \
  --pattern 'erdos-1020-proof-*.tar.xz' --dir "$work/archives"
python3 -B ci/full/plan.py --archives "$work/archives"
mkdir "$work/objects"
for job in $(python3 -B -c 'import json; p = json.load(open("meta/full/plan.json")); print(*p["core"], *p["shards"], p["join"])'); do
  python3 -u -B ci/full/check.py "$job" --minutes 6000 --mathlib "$work/mathlib4" \
    --archives "$work/archives" --objects "$work/objects" --out "$work/objects/full-$job"
done
git init -q "$work/fc"
git -C "$work/fc" fetch -q --depth 1 https://github.com/google-deepmind/formal-conjectures.git \
  9097e2f90e66d2f6244209cb1c07f7120d17ec53
git -C "$work/fc" checkout -q FETCH_HEAD
python3 -B ci/full/finish.py --mathlib "$work/mathlib4" --objects "$work/objects" \
  --formal-conjectures "$work/fc" --out "$work/full-proof.json"
```

To repeat a job that was stopped, first remove its folder `$work/objects/full-$job`. To check a single module, read its job in column 6 of `meta/full/modules.tsv`. The job `core-2` needs `core-1`, every `part` job needs both, and `join` needs all the others.
