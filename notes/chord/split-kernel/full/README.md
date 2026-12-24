# Split replay of the matching theorem

This job targets exactly

```lean
Erdos1020.Stamp.Dispatch.StampTheorem.erdos_1020 : Erdos1020.Problem
```

The comparison with the official Formal Conjectures statement lies
outside this check. The independent source build checks that link
separately. The split replay includes only the declarations reachable
from the theorem above, including the library declarations it uses.

**Completed on 23 December 2026 at 20:31 UTC.** The [full run](RESULTS.md)
passed both composition checks over 424 pages and 3,700 pieces. All 20
clean rebuild receipts matched. Every temporary assumption was discharged.
The only axioms were `propext`, `Classical.choice` and `Quot.sound`.

## Job identity

[plan.py](plan.py) checks the source inventory, ordered static names, witness
addresses, the object index, the two revised sources and the canonical digest
of the plan. The digest is
`b99a769c7ddf3136d25b03acfc665e8e03f97b8e77ef73097f9fcb3b7356cd0e`.
The [independent census](../pins.json) fixes all 1,461,389 theorem names and
all 1,652,912 declaration names with their kinds. This includes the reachable
parts of Mathlib, Batteries and Init. The census and this job both start from
the one theorem above.

Each of the 424 pages is a bounded export. Five cover the imported libraries,
20 cover the analytical and shared results, one covers two older polynomial
certificates, 13 cover the earlier 63 point certificates, and ten cover the
shared applications. Another 372 cover 2,704 signs and their local joins.
One covers the intermediate joins. The last two are reserved for the revised
closing and theorem modules. A page typically yields multiple kernel pieces.

[groups.py](groups.py) partitions each page deterministically by declaration
and module. Within a group the positions refer to the order in its own
reference export. [audit.py](audit.py) reconstructs the groups, names and
permissions. A failed group can only be replaced by **both** halves in order.
A failing singleton stops the run. The old 4,376-slot accounting plays no role
in deciding proof coverage.

## Running and resuming

From the repository root with the prepared input, run

```sh
D=notes/chord/split-kernel
K=build/kernel-run
T="$HOME/.cache/erdos-1020-general/budget/turn.py"
python3 -B -S -u "$D/full/driver.py" "$K" --turn "$T"
```

Repeat the command after stopping. Each turn requests one low-priority
`idle-split-proof` slot, starts a single-threaded worker and releases it
before requesting another. Workers budget 540 seconds and finish an in-flight
piece. Use `--turns 1` for one turn or `--only poly` for one page. No turn
can bypass the final inventory. The worker refuses to approach 45 GB free
disk or 8 GB scratch. It checks both the kernel's process peak and an
operating-system memory sample against 12,000 decimal MB. On a resource
stop it leaves the receipt set in place. Exit 75 signals a disk stop.

Use the following while the worker is stopped to audit all sealed pages.

```sh
python3 -B -S "$T" idle-split-audit -- bash "$D/local.sh" \
  python3 -B -S "$D/full/compose.py" "$K" --partial
```

The partial result explicitly records the unresolved names. Without
`--partial` the checker requires every page, every owner, a successful
clean binding, zero unresolved assumptions, the exact policy on axioms
and primitives, both independent name digests, the target signature and
the definition digest of `Erdos1020.Problem`. The output is reconstructed
in a new temporary SQLite database on every invocation.

## What a receipt establishes

Each compressed JSON file under `proof/PAGE/PIECE.json.gz` records the
SHA-256 of exactly the input NanoDa read, its byte count, the successful
checker log digest, checker version and binary digests, time and memory,
the full permissions and the typed declaration inventory. Every entry
includes both the signature digest and body digest, plus a role. Numeric
and string name components stay distinct. Signatures include ordered
universe parameters. Definitions and all inductive data stay in full.
A theorem used as a registered instance is replayed with its body at every
use. An ownership check still counts that theorem exactly once.

The worker syncs and renames a receipt before recording its digest in the
page journal and removing its projected export. On resumption an unjournaled
receipt earns no credit. The reference export stays available until its
page is completely audited and sealed. The final pass reopens every
receipt, matches every assumption to its owner, compares every repeated
declaration and rejects any cycle in the resulting graph. It produces an
explicit dependency-first order. No compiled Lean evaluator is used to
decide a mathematical proposition in this job.

The controller and local filesystem are trusted to record real kernel
executions. A digest binds data to an independently retained pin. It cannot
establish by itself that a checker executed. See also the
[pilot trust discussion](../README.md).

NanoDa computes some functions on natural numbers internally. For example,
the independent audit found that NanoDa 0.4.31 could reduce `Nat.gcd`
and `Nat.land` even with altered exported definitions. The 16 declarations
in the original Init check do not cover those functions. A separate check
compares the relevant declarations across all page references with a
fresh export of Init, including `Nat.xor` wherever it occurs. This checks
agreement with the toolchain. It still relies on the kernel's arithmetic
and on the exporter.

The worker can split a group on any checker refusal or a memory stop.
Both children must pass. A failing singleton stops the job. Inspect
`split.json` and every `*.failure.json` along with the successful receipts
when reporting a run.

See the [source history](history/README.md) and the [additional
checks](review/README.md) for the independent review conditions and
commands.

## Initial measurements

The two older polynomial certificates passed in 66 pieces, with 6,849
owned theorems, 537.135 NanoDa CPU seconds and a 6,182.38 MB peak.
The first analytical page, including `PocketAt33`, passed in seven pieces,
with 2,600 owners, 443.497 CPU seconds and a 4,159.31 MB peak. The first
partial composition checked the 73 receipts together, found 89 edges
and recorded 3,299 distinct unresolved theorem names. The subsequent
full composition found all their proofs.

The older monolithic `StampRows114Final` calibration was stopped after
7 h 45 min 54 s of NanoDa CPU, with a lifetime peak physical footprint of
20,179,912,944 bytes for a 1,192,153,280-byte input. It never returned a
verdict and earns no credit here.

## Preparing local inputs

The [pilot procedure](../reproduce.sh) supplies an independent read-only
inventory and a resolved local view of the original project objects. Given
that pilot tree in `P` and the read-only assembly directory `A`, use a fresh
`K`. Run from the repository root with the environment above.

```sh
python3 -B -S "$T" idle-split-setup -- bash "$D/local.sh" \
  python3 -B -S "$D/full/setup.py" "$K" "$P" "$A"
```

[setup.py](setup.py) rejects any other object index, rechecks both name
inventories, computes the candidate order, checks the instance registrations,
reproduces the plan and compiles the export program. The faster decimal
printer must reproduce the byte string of the 101,992,665-byte control. In
the current run the compiled exporter took 8.17 CPU seconds there. The
older interpreted writer took 112.593. The full polynomial page also has
its own independent reference digest. Neither the order proposal nor the
choice of writer earns proof credit.

## Comparing the independent rebuild

[clean.py](clean.py) checks the source hashes and imports of all 11,179
modules against the clean job plan. It requires the exact source changes
to `StampClosing` and `StampTheorem`. The two source inventories have
digests `489ecd369052494534820555b9bd17c089bac376c4a4db6ecf8bcf8ce6354df6`
and `8d1fbf48629ab30705d750a46ac02fa8635b01f1898e8f306fc538450b1fb7e3`.
The clean plan digest is
`5101c681ac07c005b2b7a30b5a3d09a9b4d1e616a828055e315fc770f3fb31ce`.
These pins deliberately make a change of proof, schedule or toolchain a
visible review event.

Use `META` for the rebuild's `meta/full`, `MANIFEST` for its
`expected.closure` and `OBJECTS` for a directory containing each received
job's subdirectory with `receipt.json` and `lib/`. Multiple input directories
are supported. The following runs between proof turns.

```sh
python3 -B -S "$T" idle-split-bind -- bash "$D/local.sh" \
  python3 -B -S "$D/full/bind.py" "$K" --meta "$META" \
    --manifest "$MANIFEST" --objects "$OBJECTS"
```

The checker reads every file named by a clean job receipt, verifies the
exact set of earlier dependencies and their object digests, and binds each
module to the source named in the schedule. The three object parts that
can contain kernel declarations are compared by digest. For any difference
[Compare.lean](Compare.lean) reads both groups anew and compares their
imports, module flags and constant declarations, including proof terms,
constructor data, recursors, universe parameters, binder names and binder
annotations. It never uses definitional equality or proof irrelevance.
The comparison covers kernel declarations. It makes no claim of identity
of editor metadata, compiler IR, plugin state or environment extensions.
The same clean plan can be checked in successive turns. Retain the source
run's independent receipts for comparison with the local job digests.

The last invocation must include `--complete`. It requires all 20 jobs,
including the join. The two revised objects are retained locally and read
directly by the last two exports. Run

```sh
python3 -B -S -u "$D/full/driver.py" "$K" --turn "$T" --admit-final
```

The worker checks the whole prefix before either final page. The driver
then requests a separate turn for the complete composition. A receipt
from a different original object inventory, a changed import digest or an
incomplete comparison is a hard failure. To yield after a turn, create
`$K/pause-after-turn` and remove that marker before resuming the driver.

The following controls need no clean-build job credit.

```sh
python3 -B -S "$T" idle-split-tests -- bash "$D/local.sh" \
  python3 -B -S "$D/full/test_full.py"
python3 -B -S "$T" idle-split-reader -- bash "$D/local.sh" \
  python3 -B -S "$D/full/check_reader.py" "$K"
```

The local controls accepted a comment-only change and rejected a new proof of
the same statement, a changed type, a changed definition and an extra
constructor. Six early clean objects matched by bytes and also passed the
structural comparison. That sample grants no credit toward any job.

After each of the two shared jobs has been compared, test the reader on
in-memory changes to its local copy. The second job also exercises missing
and changed imports. The tests read the local comparison records only.

```sh
for job in core-1 core-2; do
  python3 -B -S "$T" idle-split-controls -- bash "$D/local.sh" \
    python3 -B -S "$D/full/check_binding.py" "$K" "$job"
done
```

## Coverage and progress controls

[placements.py](placements.py) reads the original independent object walk
in read-only mode. It checks all project imports and distributes every
theorem name, including private names, over the plan. The
[result](placements.tsv) has SHA-256
`9fae60672d000fe4515bd94ada22a43d29347f39a60c7ab1d682effa764a58c7`.
The worker and final auditor compare each page's proposed owners with these
counts and byte-sorted typed name digests. The global digest is still
required. Neither the file nor the plan proves that any proof is valid.

```sh
python3 -B -S "$T" idle-split-names -- bash "$D/local.sh" \
  python3 -B -S "$D/full/placements.py" "$K" "$P/walk/names.sqlite"
cmp "$K/placements.tsv" "$D/full/placements.tsv"
python3 -B -S "$D/full/status.py" "$K"
python3 -B -S "$T" idle-split-controls -- bash "$D/local.sh" \
  python3 -B -S "$D/full/check_receipts.py" "$K" --page poly
```

The status command reads progress without modifying it. The last command
needs a checked page and uses copies in an isolated temporary directory.
It passes the *altered* digest deliberately, to exercise the internal checks
on a genuine receipt. All 11 changes were rejected, including a different
type, an extra axiom, a changed proof, a missing owner, an altered kernel
and a false success above the memory limit. The earlier toy tests also
run NanoDa on a malformed proof.

See [HANDOFF.md](HANDOFF.md) for portable setup, selecting a subset of
project objects, and admitting receipts from a separately approved worker.
The kit is metadata only. The Mac round trip uses exactly the same commands
as a second host. The [parallel run](PARALLEL.md) records the independent Linux pin, the
first imported page and the current four-worker allocation.

## A second way to check the order

[linear.py](linear.py) uses only the Python standard library. Run it on
the completed receipt directory to check the proposed dependency order.
It reads the pieces from left to right. When a piece uses an assumption,
its proof must already be in the table with the same typed name and
universe and type digest. Repeated instances must already have the same
body. Every other full declaration must agree with the first occurrence.
The reader compares the independent page census, the two inventories of
names, the complete declaration digest and the target with the result of
composition. It also recomputes the edge count from the distinct earlier
providers of each piece.

The [initial declarations](init-catalog.jsonl) are the 16 entries of the
pinned Init control export, in the catalog reader's canonical representation.
The reader fixes the two checker binaries and the catalog binary on each
platform by digest. It does not import the graph builder, the scheduler, the
receipt writer or any local Python package. Both checks rely on authentic
kernel receipts, the canonical declaration encoding and the clean-build
comparison. This extra pass does not run NanoDa a second time.

```sh
python3 -B -S "$D/full/test_linear.py"
python3 -B -S "$T" idle-split-linear -- bash "$D/local.sh" \
  python3 -B -S "$D/full/linear.py" "$K"
```

Without a complete composition the second command must fail. To test the
reader on the five library pages alone, append `--libraries`. They form a
closed prefix in page and piece order, containing 18,323 theorem owners in
13 pieces, with 20,886 imports, 1,331 repeated proofs and 78 edges. The
library test checked 26,660 full declarations with inventory digest
`18a1becc9e1f5372c098e2f6533d7c81f6a60321645ace7b7ccf5be15af14f70`.
The graph check found no missing provider in that subset. Its declaration
digest, both name digests, axiom set and all counts matched this separate
pass. These results cover the library subset alone.
