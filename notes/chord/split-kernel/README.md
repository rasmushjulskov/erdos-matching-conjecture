# Checking theorem partitions with NanoDa

The [complete replay](full/RESULTS.md) passed for the assembled matching
theorem on 23 December 2026. Start with the [full procedure](full/README.md)
to reproduce it. This page and the [pilot measurements](REPORT.md) describe
the earlier experiments that led to that procedure.

Commit names on these pages refer to the author's working repository, which is
not public. The code here is the version of commit `b786521`.

The short answer is that theorem cuts work if a separate checker enforces the
imports. A file's accepted axiom list alone is insufficient. The most
important counterexample is in [the circular pair test](controls.py).

## The trust boundary

Lean 4.34.1 can export the transitive dependencies of selected names. The
stock writer in Lean 4.37.1, `src/lean/LeanExport/Basic.lean`, is pinned by
[prepare.py](prepare.py) and recompiled with 4.34.1. [NanoDa](https://github.com/ammkrn/nanoda_lib#configuration-options)
0.4.31 can reject every axiom outside a given list. Neither tool discharges
imports across invocations. In particular, two circular proofs can both pass
their individual kernel checks.

A *page* is a bounded reference export for named targets. A *piece* is a
self-contained kernel input derived from one page. There can be several
pieces per page. The caller must pin the intended statements, declaration
inventory, toolchain and export hashes independently of the proposed split.
The sample uses [pins.json](pins.json), the pinned assembly receipt and its
source manifest. The ordinary writer supplies the first page. For subsequent
pages [bounded.py](bounded.py) changes only the writer's lookup and initial
allocation. It can replace an earlier theorem with its type. It cannot replace
a definition, opaque body, inductive, constructor or recursor. The upper tree
also needs the lookup to read small joining modules without loading their
transitive imports into Lean. No imported module or Lean proof is modified.

* [project.rs](src/bin/project.rs) schedules and projects expressions, constants
  and whole mutual blocks, renumbering local tables. The checker distrusts this
  program and the proposed schedule.
* [catalog.rs](src/bin/catalog.rs) reads the actual bytes of every reference
  and piece. It requires the pinned format and canonical JSON. It replaces
  local indices with domain-separated SHA-256 digests of the expressions,
  universe levels and names they denote. Numeric and text name components stay
  distinct. An interface binds the name, **ordered named level parameters**
  and type. A full record binds the entire declaration including the value or
  proof. Every inductive member binds the whole mutual block and all rules.
  Only local binder spellings and binder annotations are erased. Lean's
  expression table merges alpha-equivalent expressions and may retain the
  first such spelling it visits. Binding is preserved by de Bruijn indices.
  No beta, delta or arithmetic reduction is used in this comparison.
* [order.rs](src/order.rs) checks the references in types, bodies and recursor
  rules of each piece. A referenced constant must already be present. The
  exception is the current mutual inductive block, checked as a unit by
  NanoDa. The reader also checks the implicit dependencies of literals.
* [instances.py](instances.py) reads Lean's imported scoped and global instance
  registrations. Instance definitions already retain their bodies. Some
  instances are stored as theorems. Those retain their proofs everywhere,
  with the same digest, and are checked again wherever needed.
* [verify.py](verify.py) reconstructs the axiom policy for every piece from
  its actual records. It insists on the exact standard axiom signatures and
  primitives in the pinned Init export. Only `propext`, `Classical.choice`
  and `Quot.sound` are eligible as real axioms. The other allowed names must
  be theorems with identical signatures and earlier owners. The strings sent
  to NanoDa must also be unambiguous. NanoDa is run with one worker, hard
  rejection of unlisted axioms, and its Nat and String extensions enabled.
  A nonzero exit, an unexpected checked count, a changed input, a failed
  resource check or an unmatched repeat aborts the audit.
* [ledger.py](ledger.py) starts empty. It stores a theorem owner and the full
  declaration and interface digests only after kernel acceptance and coverage
  of that page. It reads back only the entries needed on the next page. It
  accepts no previous database, worker success flag or saved kernel log.
* [Reach.lean](Reach.lean) and [reach.py](reach.py) separately walk declaration
  references in the original objects. The planning walk inspects all generated
  signs in bounded groups, follows their external references into the common
  base and requires the actual final theorem to reach every group. Some
  generated modules contain copies of the same equation lemma. The walk
  compares their names, universe parameters, types, mutual names and proof
  expressions before using a common representative. Unresolved dependencies
  and reachable ambiguous names fail the walk. It grants no proof credit.
  When asked for the final theorem, the checker additionally
  requires the pinned sets of theorem names and of all declaration names and
  kinds, and [the exact type and definition of the target](upper.py).
  Each set hash uses UTF-8 compact JSON arrays of typed name components,
  sorted by their bytes, one per line. For the second hash each line also
  begins with the declaration kind and one space.

The composition argument is induction on accepted pieces. Substitute the
earlier proofs for the temporary assumptions in the next piece. Signatures
match, every reused definition has its original body, and all dependencies of
that piece were checked there or in a predecessor. No assumption can depend
back on this piece. The induction leaves only the real axioms. Coverage of the
reference and unique ownership are checked before a page can supply names.
An explicit repeat of a previously checked proof is allowed only with its
original body. If omitting a proof blocks conversion, keep its body using the
projector's fourth argument (theorem indices) and authorize that exact repeat
by structured name in `verify.pages`. If it had already been cut in the page
reference, regenerate that reference with the proof retained as well.
The kernel still checks the repeat.

The argument assumes a faithful reference, reliable hashing, the reader and
ledger, and the correctness of NanoDa including its primitive reductions.
[Crosscheck](crosscheck.py) independently regenerates one unmodified stock
export of the sample and compares **all** normalized declaration records with
the page union. This also reports actual library origins. No Mathlib facts are
installed as trusted library assumptions. A release must independently pin
the final statement and all page roots against the clean release objects.

## Reproduction on the development Mac

Run from the root with a fresh output directory. The private assembly path
points to its `build/assembly` directory. The sample reads its stores, bank
and run records without writing there. The small test needs none of them.

```sh
d=notes/chord/split-kernel
turn="$HOME/.cache/erdos-1020-general/budget/turn.py"
python3 -B -S "$turn" split-toy -- bash "$d/local.sh" bash "$d/reproduce.sh" toy build/split-toy
python3 -B -S "$turn" split-sample -- bash "$d/local.sh" bash "$d/reproduce.sh" sample build/split-sample "$ASSEMBLY"
```

The prerequisites are Python 3.10+ with SQLite, Rust and the crates in
[Cargo.lock](Cargo.lock), Lean 4.34.1, the 4.37.1 exporter source and NanoDa.
The sample additionally needs this project's pinned Mathlib library.
The build uses offline Cargo. On an empty crate cache, fetch the locked public
dependencies first. [local.sh](local.sh) accepts `LEAN_BIN`, `MATHLIB_PATHS`,
`EXPORT_SOURCE`, `CARGO_TARGET_DIR` and `NANODA_BIN` overrides. On another
platform supply the separately verified binary hash as `NANODA_SHA256`.
Keep the source and statement pins fixed. These results are specific to the
recorded objects and platform.

The sample writes the portable summary `results.json`. Its positive receipt is
`check/audit/report.json`. Its separate `stock/comparison.json` must have zero
differences. `check/leaf.json` records the tested leaf's interface with the
join. A further [eight-point batch](leaf8.py) is independently checked in
`eight-result/audit`. It overlaps the first experiment. Never add their
proof counts. `upper/conditional.json` measures the join for four results.
[The single-statement check](scope.py) selects just the matching theorem,
keeps every available proof it uses and checks every record against the
original four-result export. It also checks the names and declaration kinds
against the separate object walk. Its output is `single/scope.json`. Both
joins have open premises. Neither join nor the name inventory in
`walk/inventory.json` can serve as a proof receipt.

The checker can also audit a custom single-page input with
`python3 -B -S notes/chord/split-kernel/verify.py --help`. For several pages,
supply a generator of pinned references, roots and ordered pieces as in
[campaign.py](campaign.py). It may release the previous page's raw scratch
files once the checker asks for the next page. Retain the source pins and logs.

To try a finer split after `sample`, rerun the checker in a new directory.
The [refinement](refine.py) uses the prior input files as a proposed grouping.
It reads no prior audit result and checks all proofs from the beginning.
Its [measurements](refined.json) give the digest, number of new proofs,
imports, input size, CPU time and memory for every subdivision. The group
index refers to the order in the first table of the [report](REPORT.md).

```sh
out=build/split-sample
python3 -B -S "$turn" split-refine -- bash "$d/local.sh" python3 -B -S "$d/refine.py" \
  "$out/pinned" "$out/resolved" "$out/check" "$out/refined"
```

## Partition format

The compiled command `project REFERENCE PLAN OUT [ALWAYS_FULL]` takes the
reference NDJSON, a JSON array of pieces, an empty output directory and an
optional JSON array of theorem indices whose proofs must always be included
when referenced. Each piece is an array of zero-based indices counting only
theorem records in the reference, in file order. A simple initial plan groups
consecutive theorem records in dependency order. A later page may repeat
some instance proofs in full. Omit their indices from the owner list and
use `ALWAYS_FULL`. The checker reconstructs actual ownership and dependencies
from the projected records. A bad plan therefore fails even if the partitioner
returns successfully. For an example see [pilot.py](pilot.py).

For the first page, pass the SHA-256 of an independently anchored reference,
the exact list of desired root theorems and a pinned instance registration
list. On later pages the checker additionally demands that each temporary
axiom already have an owner. The name walk for the final matching claim is
for that target alone. To certify additional targets together one needs the
union of their name inventories.
