# A bounded second-kernel check of the matching theorem

**Pilot result, 23 December 2026.** Two partitions of the same sample passed
NanoDa. Peak memory was **9.25 GB in 16 pieces** and **7.85 GB in 34 pieces**.
A complete NanoDa check of the matching theorem remains open.
The [procedure and trust assumptions](README.md) and [machine-readable
measurements](results.json) accompany this report.

The target is

```lean
Erdos1020.Stamp.Dispatch.StampTheorem.erdos_1020 : Erdos1020.Problem
```

The input is the first assembly's 11,179-module snapshot
`20261223-052204-low65`. The SHA-256 of the source list is
`489ecd369052494534820555b9bd17c089bac376c4a4db6ecf8bcf8ce6354df6`.
The original assembly run used existing objects and recorded replays. All
measurements below refer to that snapshot. Any new clean build needs its own
input pins. This experiment makes no change to the matching proof.

## What passed

* Four small theorems forming a diamond checked in one export and in four
  separate pages with the same inventory. Explicit replay of a proof worked
  with one owner. A theorem used as an instance was retained in full.
* The main sample checked **23,998 distinct proofs** in 16 pieces over three
  pages. The original exporter was then recompiled unmodified in a separate
  directory. Its 330,334,691-byte output for the same twelve roots agreed
  on **every one of 33,573 normalized declarations**, including proof bodies,
  definitions and recursor rules. The common inventory digest is
  `905aa71bf7b05d50bfc96136e7bf538ee2b1168fe8bca18d7e68805bb5c029b7`.
* The 23,998 proofs came from 821 modules. They include 12,136 project
  proofs, 8,249 from Mathlib, 3,560 from Init and 53 from Batteries. Of the
  8,525 distinct instance theorems registered in the sample environment,
  473 occurred in the export. There were 247 additional full proof checks
  for instances. Only `propext`, `Classical.choice` and `Quot.sound` survived
  as axioms.
* The proof of `S9ed18a7dd.sign` for slot 4148 was used to derive
  `Erdos1020.Stamp.Dispatch.StampSlots4148.held`. Its interface digest
  `cba1a68f22b4735214a5a06c087954f49c2acf10430c8d76e7112f345c2ec430`
  matched the closing tree. All shared records of this sample and that tree
  agreed, allowing for this one import.
* In a separate ten-piece run, all eight point proofs for slots 1069–1076
  supplied `StampSlots1069.held`. The join depended on the library piece and
  each of the eight sign pieces. Its interface digest
  `036ee7017704a0263d1ff0cd610fbc216b9c31ee174c962adc1068c0ad91373f`
  matched the same closing tree. This independent sample checked 15,169
  proofs. It includes slot 1069 again and overlaps the library of the main
  sample. The counts must not be added.
* All 19 negative controls failed as intended. A changed import type, changed
  universes, a missing theorem, a duplicate owner, a changed definition,
  unexpected axioms, an altered real axiom, a stub in place of an instance
  proof and a wrong coverage digest all failed. Replacing a proof with its
  type **in both the reference and the piece** defeated a simple byte
  comparison but failed inside NanoDa. Two circular pieces each passed
  NanoDa separately and their composition was rejected.

## What remains open

A separate timing test loaded only the closing part of the proof. Its four
outputs were `erdos_1020`, `exact_problem`, `all_sizes` and `extremizers` in
the `Erdos1020.Stamp.Dispatch.StampTheorem` namespace. The exact interface
of the first and the pinned body of `Erdos1020.Problem` were checked. That
combined export has **376 open inputs** consisting of 372 leaf theorems
and four theorems from `StampLow65`. The closing tree passed NanoDa only
under those assumptions. The checker rejected it as a standalone proof.
The two samples above test connections to that tree in separate ledgers.
No complete second-kernel verification is claimed.

The [matching theorem alone](scope.json) has **373 inputs at that boundary**.
They are exactly the 372 leaf theorems and `StampLow65.final_problem`.
The [single-statement test](scope.py) kept all the available proofs on the
path to this one result. All 10,003 records matched the four-output export.
Every name and kind agreed with the independent walk of the original
objects, with each temporary assumption found as a theorem. The 56.34 MB
projection took NanoDa 2.34 CPU seconds at 210 MB peak RSS. The standalone
claim was again rejected. These are temporary inputs to this experiment,
not missing premises in the assembled Lean theorem.

The four-output conditional export was 57.90 MB. Lean used 33.05 CPU seconds and
5,991 MB peak RSS to make it. NanoDa took 2.50 CPU seconds at 212 MB RSS.
The theorem type digest, computed from the expected names independently
of the exported proof, is
`f077a17fe7af735516659abf580e0f3ac05223b9685dc049b27db504c19ab4bc`.
The digest of the definition of `Problem` is
`de5c9997e75635df1d2f101266af92405d82e02ce9f9172f3d115b9e57fbc2c2`.
Statement equivalence with Formal Conjectures was outside this experiment.

## Measurements

The test used one shared job on Apple Silicon, Lean 4.34.1 and NanoDa 0.4.31.
Each row gives the on-disk input to one fresh NanoDa process, its CPU time,
maximum resident set from `wait4` and the highest lifetime physical footprint
observed by the sampler. Units are decimal MB and seconds. Sampling can miss
the end of a short process. A resource violation or abnormal exit invalidates
the check. The other processes in the workflow run sequentially.

| Piece | Input | New proofs | Imports | File MB | CPU s | RSS MB | Footprint MB |
|---:|:---|---:|---:|---:|---:|---:|---:|
| 0 | Shared library and tables | 14,207 | 0 | 114.87 | 42.25 | 5,405.93 | 5,408.15 |
| 1 | 1069, point | 274 | 488 | 6.14 | 3.40 | 345.90 | 345.05 |
| 2 | 274, strip | 291 | 514 | 22.25 | 15.48 | 1,143.96 | 1,091.27 |
| 3 | 653, rectangle R | 1,063 | 549 | 43.56 | 42.82 | 1,377.22 | 1,148.42 |
| 4 | Further shared tables | 487 | 434 | 8.20 | 75.39 | 9,243.79 | 9,248.01 |
| 5 | 2958, point | 572 | 488 | 8.62 | 11.80 | 709.74 | 708.90 |
| 6 | 1732, strip | 291 | 514 | 22.11 | 15.38 | 1,121.71 | 1,071.27 |
| 7 | 712, rectangle R | 1,063 | 549 | 43.59 | 42.16 | 1,373.54 | 1,143.03 |
| 8 | 950, rectangle W | 1,063 | 549 | 43.62 | 42.42 | 1,376.21 | 1,143.13 |
| 9 | Shared agreement proofs | 1,302 | 533 | 10.12 | 89.51 | 3,334.36 | 3,307.88 |
| 10 | 1030, strip | 160 | 514 | 12.33 | 7.46 | 633.80 | 582.93 |
| 11 | 908, rectangle W | 578 | 549 | 23.92 | 19.59 | 983.20 | 810.50 |
| 12 | 4148, strip | 380 | 519 | 22.42 | 18.76 | 1,270.12 | 1,269.84 |
| 13 | 4148, assembly | 4 | 451 | 25.67 | 0.30 | 34.05 | 32.85 |
| 14 | Earlier shared tables | 464 | 499 | 6.49 | 73.03 | 7,669.69 | 7,672.14 |
| 15 | 107, earlier point | 1,799 | 478 | 10.43 | 217.92 | 4,501.88 | 4,499.41 |

The second run has a separate owner ledger. Its indices start at zero again.

| Piece | Input | New proofs | Imports | File MB | CPU s | RSS MB | Footprint MB |
|---:|:---|---:|---:|---:|---:|---:|---:|
| 0 | Shared library and tables | 12,966 | 0 | 96.76 | 43.98 | 4,712.28 | 4,712.16 |
| 1 | 1069, point | 274 | 488 | 6.14 | 3.52 | 342.11 | 341.26 |
| 2 | 1070, point | 274 | 488 | 6.14 | 3.47 | 334.76 | 333.91 |
| 3 | 1071, point | 274 | 488 | 6.14 | 3.47 | 340.72 | 339.87 |
| 4 | 1072, point | 274 | 488 | 6.14 | 3.47 | 338.61 | 337.76 |
| 5 | 1073, point | 274 | 488 | 6.14 | 3.52 | 344.39 | 343.54 |
| 6 | 1074, point | 274 | 488 | 6.14 | 3.48 | 330.01 | 329.16 |
| 7 | 1075, point | 274 | 488 | 6.14 | 3.49 | 334.73 | 333.87 |
| 8 | 1076, point | 274 | 488 | 6.14 | 3.46 | 357.07 | 356.22 |
| 9 | 1069–1076, assembly | 11 | 455 | 23.84 | 0.28 | 31.92 | 30.74 |

The sixteen inputs total 424.34 MB. They used 717.65 seconds of NanoDa CPU.
The separate eight-point experiment used 169.69 MB of kernel inputs and
72.12 seconds of NanoDa CPU. Slots 2958, 1732, 712 and 950 have the largest
total sign-specific primary objects in their respective groups. This is a
size stress test. Reduction cost can differ greatly even for similar sizes.
For example, the 8.20 MB shared table in piece 4 used far more memory than
any rectangle.

| Main sample page | Raw export MB | Projected MB | Lean export CPU s | Lean RSS MB | Read plan and project CPU s |
|:---|---:|---:|---:|---:|---:|
| Initial signs and shared library | 169.15 | 186.82 | 102.47 | 5,676 | 7.16 |
| Largest sign objects | 101.99 | 126.14 | 112.59 | 5,347 | 1.73 |
| Smaller cases, leaf and earlier point | 77.51 | 111.38 | 78.31 | 5,465 | 1.98 |

The largest page used 355.98 MB for reference and projected files together.
The temporary owner database was 7.95 MB. The largest projector RSS was
449 MB. The separate comparison against the stock export took 269.16 CPU
seconds to export, 6.35 to read and 6.36 to find theorem origins. Its peak
RSS was 5,939 MB. A comparison export of the entire final proof would defeat
the purpose of the split.

## Finer partition

The [second partition](refine.py) cuts the two largest table groups into
blocks of up to 64 new theorems each. It also splits the old point proof
into blocks of at most 360 new theorems. Those counts refer to owners.
An instance or other required declaration can occur in several pieces.

The checker started with an empty ledger. All 34 pieces passed with the
same 23,998 owners, 33,573 normalized records, three real axioms and stock
inventory digest as the first partition. Total NanoDa CPU time was 703.13
seconds. The projected files totaled 456.42 MB. This run measures the same
proofs again and contributes no additional theorem coverage.

The table gives peak memory in decimal GB, summed CPU seconds and summed
input MB. Peak memory is the larger of maximum RSS and sampled physical
footprint. The [individual measurements](refined.json) include all pieces.

| Original group | Pieces | Peak GB before | Peak GB after | CPU s before | CPU s after | MB before | MB after |
|:---|---:|---:|---:|---:|---:|---:|---:|
| 4, shared tables | 8 | 9.25 | 4.14 | 75.39 | 74.67 | 8.20 | 18.07 |
| 14, earlier tables | 8 | 7.67 | 4.14 | 73.03 | 70.65 | 6.49 | 12.53 |
| 15, earlier point 107 | 5 | 4.50 | 7.85 | 217.92 | 195.76 | 10.43 | 26.59 |

For these two tables the smaller groups substantially reduced peak memory
at little CPU cost. Repeating definitions and interfaces increased input
volume. A smaller group can still use more memory, as the earlier point
shows. I would start by subdividing the tables, keep the point intact
and apply a memory limit to every invocation. That combination is a
scheduling recommendation. The two measured runs used different partitions.

## Estimate for one worker

The [cost model](estimate.py) uses the sign-specific primary object sizes
from all 2,704 later slots. The numbers below are planning scenarios, not a
timing interval with statistical coverage. There are only one to three
observations per class.

| Type | Counts by increasing size class | Measured slots used to price those classes |
|:---|:---|:---|
| Packed point | 539, 1,334 | 1069 then 2958 |
| Strip | 272, 300, 17 | 1030, the mean of 274 and 4148, then 1732 |
| Rectangle | 71, 171 | 908 then the mean of 653, 712 and 950 |

The weighted sign checks alone are **9.35 CPU-hours** and **34.38 GB**
of projected input. As a cross-check on the class weights, the same
calculation predicts 1,282,662 sign-specific theorem names. The independent
object walk found 1,304,331, a difference of 1.66% relative to the walk.
This tests the approximate volume only. It cannot validate the runtime
prediction because individual reductions vary in cost.

The model separately charges the 65 earlier signs as
44.86 to 65 equivalents of the observed older point. The first figure
scales by bytes, the second by count. The two old polynomial pilots
(including the 59.95 MB one) could behave differently. The shared-proof
allowance uses the library once, ten further point groups and thirteen
groups each of agreements and earlier schedules. For the 372 assembly
leaves it uses the one-sign and eight-sign measurements. Export, parsing
and projection are priced from the two recurring pages, at about
0.73–0.91 CPU seconds per MB of projected input, plus the independent
read of each piece.

These inputs give **12.9–14.1 CPU-hours for NanoDa** and about **9.2–11.7
hours** for making and inspecting its inputs, or **22.1–25.8 CPU-hours**
before the unmeasured static analytic base. The model includes the diagnostic
closing join once. The full term export for that join must be regenerated with
the actual eligible imports.

For planning, I would allow **about 24–34 CPU-hours** on a comparable Mac
core for a first complete run. The extra 2–8 hours are an explicit sensitivity
assumption. The earlier wide-cut check
took 1,989 seconds elapsed for 53,880 declarations over 1,583 project
modules. The current analytic base and tables excluding the 65 earlier
signs have about 2.8 GB of primary objects against roughly 1 GB for the
earlier comparable analytic closure. Scaling that time by bytes and allowing
for export gives about two hours. Four times that allowance gives the slow
scenario. Reduction cost is highly uneven, so this is not an upper bound.
Queueing, a clean Lean rebuild, retries and later independent reviews are
outside these numbers. The old unsplit `StampRows114Final` process checks
a different proof and is excluded.

For the modeled workload the projected files would occupy about 44–45 GB,
and references another 31–36 GB if kept simultaneously. Keeping every file
could cost over 80 GB before the existing Lean objects and toolchain. With
streaming, I would budget **8–10 GB of free scratch space** beyond those
inputs. The model prices about 2.3 GB of per-piece metadata. Add a
sub-gigabyte ledger by scaling from the sample, one live reference and its
projections, planning data, logs and headroom for larger analytic pages.
Actual disk use depends on the maximum page size and retention policy.
The 34.24 GB of existing project primary objects exclude Mathlib, companion
files and the toolchain. They were read in place.

No Linux or GitHub runner was tested. A 12 GB budget worked on the measured
pieces. It must still be tested on the remaining analytic proofs, on the two
old polynomial pilots, and on other hardware. Budget separately for the OS and
the checker driver.

## What the full theorem uses

The separate [object walk](reach.py) resolved all 11,179 project import and
source keys, checked the assembly object hashes while reading them, and
traced the named final theorem with its dependencies. The inventory includes
the standard quotient and literal dependencies used by the exporter. It
matched all 33,573 names and kinds in the stock comparison. The two samples
also agreed on every one of their 21,063 shared declaration records. All
35,720 distinct sample names were found with the right kinds in the full
walk.

| Kind | Reachable names |
|:---|---:|
| Theorems in the 2,704 sign-specific module groups | 1,304,331 |
| Other theorems, including shared libraries, the earlier 65 signs and the assembly | 157,058 |
| Definitions | 188,107 |
| Members of inductive blocks | 3,391 |
| Opaque declarations | 18 |
| Quotient primitives | 4 |
| Axioms | 3 |
| **Total** | **1,652,912** |

Every future complete run for this target must reproduce the set of
**1,461,389 theorem names**. Its SHA-256 is
`90ea217fe44cd589205f28f06d29a15572f82be0f40d51f542114af5ef33398e`.
The hash covering all names with their kinds is
`0e72ada5ccca45f8183bce132e4d1363e0cb7155c8dffc549f1132620d164429`.
The [pinned checks](pins.json) apply to this snapshot and this root.
The walk took 185 seconds wall time including the sample consistency test.
Peak child RSS was 5,685 MB. The name database occupied 199 MB.
This establishes a coverage target. It does not check the 1.46 million
proof bodies.

Two details matter for the full check.

1. The application reaches all 2,704 sign constants. It also refers to
   the 2,704 layouts and to 831 each of the interval proofs, spot definitions
   and index definitions. All 5,197 additional references resolve to names
   already reached in the numerical modules. Preserve the auxiliary proofs
   and the **full definitions** when building the leaves.
2. Generated modules contain 702 occurrences of three reachable equation
   lemmas in `Erdos1020.Dyad.Make`, namely `lineX.eq_1`, `lineY.eq_1` and
   `vertical.eq_1`. The walk checked equality of the theorem names, level
   parameters, types, mutual names and proof expressions before counting
   one of each. The proof checker has a separate requirement that every
   repeated full declaration match its canonical digest.

## How to reach the final target

The large assembly is a directed graph. It does not have to fit in one Lean
environment or one Rust process. A production run should use the following
order.

1. Pin a clean assembly record. Resolve the 11,179 source and import keys,
   then hash the objects at the point of use. Extract the instance registrations
   for every group. A broader scope can introduce more registrations than the
   pilot's list. Preserve the union when selecting cuts.
2. Start with the shared library, analytic lemmas and table proofs. A page may
   introduce additional shared proofs. Sort them ahead of their consumers.
   Use bounded groups of actual declarations. Keep mutual inductives intact.
3. Process the 65 earlier receipts and the analytic application to
   `StampLow65.final_problem`. Separately, use the 372 groups in the pinned run to
   build the remaining 2,704 signs and their leaf theorems, such as
   `StampSlots1069.held`.
   Each page can use only already owned theorems. Preserve original slot numbers.
4. Regenerate the closing tree for the single matching root against the
   resulting owner set. Its temporary
   imports must match those exact earlier proofs. The diagnostic top export
   alone cannot be appended as a certificate. In particular it repeats common
   library theorems which should now be imported or explicitly replayed.
5. Require the exact interface of
   `Erdos1020.Stamp.Dispatch.StampTheorem.erdos_1020 : Erdos1020.Problem`,
   the pinned definition of `Problem`, the three standard axioms and full
   coverage. Check the other three roots separately if required for a release.
   The upstream statement comparison is a separate task.

For production, feed pages to the checker in one run and release the raw files
after each page. The current checker deliberately refuses to resume from an
existing ledger. All-at-once retention of raw exports is unnecessary. The
prototype does not yet generate the complete analytic partition, schedule the
full roster or authenticate checkpoints across different machines.

A large reduction inside one theorem may still exceed the budget even in a
small file. Splitting the surrounding declarations cannot fix that particular
failure. Test a single declaration first. If it genuinely exceeds the limit,
it needs a smaller proof in Lean or a separately reviewed kernel change. A
failed piece grants no credit. If a body is needed for conversion, repeat the
full original proof explicitly. Never add a real axiom to get past a failure.
