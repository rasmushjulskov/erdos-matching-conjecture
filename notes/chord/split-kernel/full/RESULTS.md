# Complete second-kernel check of the matching theorem

**Passed on 23 December 2026 at 20:31 UTC.** NanoDa 0.4.31 checked the
proofs in 3,700 pieces. Both composition readers found a proof for every
temporary assumption. The resulting theorem has no numerical premise.

```lean
Erdos1020.Stamp.Dispatch.StampTheorem.erdos_1020 : Erdos1020.Problem
```

In the [statement](../../../../src/Erdos1020General/DyadStatement.lean#L36),
$f(n,r,k)$ is the largest size of a family of $r$-subsets of an $n$-set
with no $k$ pairwise disjoint members. For $r\ge3$, $k\ge1$ and $n\ge rk-1$,

$$
f(n,r,k)=\max\left\{\binom{rk-1}{r},\ \binom nr-\binom{n-k+1}r\right\}.
$$

The two sizes come from taking all $r$-sets on $rk-1$ points or all
$r$-sets meeting a fixed set of $k-1$ points. The difficult direction is
the upper bound. In the final assembly, `StampLow65.final_problem` requires
the signs on `LowLine.LowLineFourJoin.later`. `StampClosing.held` combines
their proofs. `StampClosing.pending_count` proves that the list left over
has length zero. `Collect.nothing` discharges that empty list in the
theorem above. Both the type of this theorem and the body of
`Erdos1020.Problem` were checked against independent pins.

## What was checked

| Quantity | Result |
|---|---:|
| Project modules bound to the clean build | 11,179 of 11,179 |
| Rebuild job receipts matched | 20 of 20 |
| Pages and pieces | 424 and 3,700 |
| Later signs in the 372 leaf pages | 2,704 of 2,704 |
| Distinct declarations | 1,652,912 |
| Theorem names, each with one designated proof | 1,461,389 |
| Uses of an earlier theorem as an assumption | 1,839,263 |
| Additional checks of proofs of registered instances | 59,759 |
| Distinct dependencies between pieces | 75,762 |
| Unresolved names | 0 |

The only axioms were `propext`, `Classical.choice` and `Quot.sound`.
The inventory includes all library declarations reachable from the
target. The five library pages own 18,323 theorems from Init, Batteries,
Mathlib and their dependencies. Unrelated parts of these libraries
are outside the scope.

[Composition](compose.py) reopened all the receipts, checked each
declaration against its page reference, required agreement between
repeated declarations and constructed an acyclic order. The
[second reader](linear.py) then read that order from left to right.
Each assumption needed a strictly earlier proof with the same name,
ordered universe parameters and type. Each repeated instance also needed
the same proof body. The two readers agreed on the full declaration
inventory, including the values of definitions and the proofs. They
read the same kernel receipts. Their agreement tests the composition.

The [first 422 page seals](history/QUEUE.md) were unchanged. The last two
pages added six proofs in `StampClosing` and one in `StampTheorem`.
The [page table](history/order.tsv) gives the checked order, worker,
cost and seal for each page. Within a row with $p$ pieces the addresses
are `0000` through $p-1$, zero-padded to four digits. Expanding the rows
reproduces the complete order byte for byte after canonical JSON encoding.

## Relation to the clean Lean run

The independent build used Lean 4.34.1 at
`5045d0056413266e57c625dcd7c365b10e377c52` and Mathlib at
`d13f23b723b8a846827a245b89c10fc7d3f11612`. The [receipt audit](review/receipts.py)
read the clean plan, all 11,227 object files, and `build/kernel-run` as
its third argument. It reported zero missing jobs and `{'same': 20}`.
There were 10,362 project modules on macOS and 817 on Linux. The clean
Lean build repeated 54 modules alone and passed them all.

For 11,144 modules the object layers containing declarations were
byte-identical to the original inputs. For the other 35, [Compare.lean](Compare.lean)
compared 1,251 declarations structurally, including proof terms. All
agreed. This comparison concerns kernel declarations, imports and module
flags. It gives no guarantee about editor metadata, compiler IR or
environment extensions. The final two exports used the clean closing
objects directly. [Altered copies](check_binding.py) of the records
for all 20 jobs exercised 258 negative controls. Every change was rejected.

**The Formal Conjectures comparison is outside the NanoDa check.**
The separate clean Lean run reported `PASS` for
`FC9097.Erdos1020.proved : FC9097.Erdos1020.erdos_1020_statement`
and for the problem, sizes and maximizers wrappers. Its result file
`full-proof.json` had SHA-256
`c748d3af4db9309e780adf0621162c38d1d058e4e3c28eac139b9bed5f003229`.
The split replay follows only the matching theorem named at the top.
It makes no separate second-kernel claim for the other wrappers or the
equality classification.

## Conditions from the checking-tools review

The [review procedure](review/README.md) records the source of the
independent checks from `699b6d6` and the single memory-allowance edit.
The [revision history](history/README.md) lists the versions in use
throughout the run, including changes to scheduling, locks and worker
validation. The closing steps and both full readers used
`678865fe5723fa611bae9084ec2e97a577e87658`. Some early turns began before
their code was committed. The receipts identify the checker binaries
and inputs. They do not identify a Python revision per running process.
All four retained Linux transfer manifests matched their recorded sources.

* **Splits and refusals.** There were no `split.json` files and no
  `*.failure.json` files on either host. No NanoDa group was refused or
  subdivided during this run. The separate Lean retries above are counted
  only in the clean build. All 107 Linux result archives, their seals and
  the 106 service records following the pilot matched on both hosts.
* **Arithmetic.** NanoDa computes some natural-number functions internally,
  including `Nat.gcd` and `Nat.land`. We reran [the auditor's comparison](review/primitives.py)
  over 644 references including worker copies. The fresh Init export
  matched the [544-declaration catalogue](review/init-544.jsonl).
  On the [424 distinct pages](review/init_coverage.py), 543 declarations
  occurred 145,563 times with zero differences. `Nat.xor` was requested
  and absent everywhere. Every relevant Init theorem had a full proof.
  This tests the exported declarations against the toolchain. It still
  relies on the implementation of arithmetic inside NanoDa.
* **Trust.** The check relies on the exporter, the kernels, the canonical
  encoding, the composition and comparison tools, SHA-256 and authentic
  execution records. A receipt digest cannot prove that a program ran.
  This is a private machine check. The mathematical argument has not been
  independently reviewed in full.

## Cost and reproducibility

| Worker | Pages | Pieces | Later signs | NanoDa CPU seconds | Peak MB |
|---|---:|---:|---:|---:|---:|
| Original Mac queue | 97 | 929 | 481 | 20,176.921 | 6,773.34 |
| Mac one | 108 | 878 | 696 | 15,288.689 | 9,428.02 |
| Mac two | 112 | 972 | 713 | 15,746.167 | 11,316.72 |
| Linux | 107 | 921 | 814 | 17,780.134 | 344.05 |
| Total | 424 | 3,700 | 2,704 | 68,991.911 | 11,316.72 |

Peaks are decimal MB for one NanoDa process. The largest was
`application-004/0002`. The projected inputs totalled 50,389,435,091
bytes, including repeated declarations. The CPU total excludes export,
transfer, the clean Lean build and both composition readers.

The [machine record](history/final.json) includes the raw file hashes
under `sha256` and the separate canonical digests in `composition`.
The canonical clean binding is
`eb29877f6a62a437e3f9c08d6adb2b90a4a4d671da231c3e76c62377b483a47b`.
The declaration inventory digest is
`45ec089e9e2ee7961fe821df670cd1b1ae173e72962fed4f1425bd588a6c0abc`.

To compare this record with the retained December 23 run, use the
following from the repository root.

```sh
X=notes/chord/split-kernel/full
K=build/kernel-run
python3 -B -S "$X/review/prefix.py" "$K" --after
python3 -B -S "$X/review/record.py" "$K" | cmp - "$X/history/final.json"
python3 -B -S "$X/review/record.py" "$K" --pages | cmp - "$X/history/order.tsv"
```

These commands compare the saved measurements and pins. For an independent
execution, use the [full replay](README.md) and [additional checks](review/README.md).
New timings will change receipt and page hashes.
