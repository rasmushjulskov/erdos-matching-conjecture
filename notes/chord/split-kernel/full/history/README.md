# Code used during the December 23 run

These are historical copies, for reading and comparison. Start a new run
with the [current driver](../README.md#running-and-resuming). Some of
these early programs work directly in a particular scratch tree, can
remove checked temporary exports or can suspend a controller. Do not run
them against a live job.

The original Mac run began with development versions of the files in
`ac24e97`. The table identifies the commits containing the code as it
evolved. A commit time is **not** a per-piece version stamp. In particular,
some turns started during local editing and before the next commit.
The receipts identify the exports and checker binaries. They do not
identify the exact Python interpreter state of a running controller.
The full composition reopens the receipts with one version of the reader.

| Commit | Role in this run |
|---|---|
| `0e00884`, `0a2bad0` | Prototype, kernel controls, object walk and reference census |
| `ac24e97` | Fixed full plan, initial proof turns, worker and composition |
| `319680a` | Source schedule and object comparison |
| `13b8ad5` | Check ownership against the separate census, require each declaration to be in the reference, add portable receipts |
| `06cbad4` | Local workers and Linux pilot followed by a bounded service |
| `6109897` | Recheck platform and export provenance at composition |
| `6323a5b` | Distribute unstarted pages by estimated duration |
| `28df7df` | Reserve time near the end of a shared turn |
| `6694e49` | Second reader for the proposed order |
| `c701413` | Change the allocation after the third Mac slot opened |
| `27991b0` | Stagger heavy layouts and give the binding step a separate local lock |
| `97af9fb` | Test the binding checks on altered copies of actual job metadata |
| `98acf7d` | Retain the early Python tools and three transfer manifests |
| `9ac79de` | Bring in the independent Init and receipt checks and validate the earlier manifests |
| `b14c420` | Return the 30 unstarted point pages after measuring the Linux queue |
| `5c7848b` | Verify all four retained Linux transfer manifests against their source trees |
| `6ebfc7e` | Reconcile Linux results with local copies, record the first 422 pages with the existing readers |
| `678865f` | Pin that preliminary set, finish the clean binding, replay both closing pages and run both composition readers and the final audits |

The [queue record](QUEUE.md) gives the measurements before the last
two pages. The [completed run](../RESULTS.md) used the split checker at
`678865fe5723fa611bae9084ec2e97a577e87658` for the final steps. The
[record writer](../review/record.py) was added afterwards to transcribe
those outputs into [the result](final.json) and [the page order](order.tsv).
It takes no part in checking a proof or admitting a receipt.

The changes in `27991b0` to `run.py` and `bind.py` affect scheduling and
locking. The earlier portable and ownership changes also strengthened
checks. All pages remain subject to the same final census, acceptance
rules and object comparison.

The change to `run.py` in `b14c420` allows the new queue order and
preserves the previous layout serialization. Both endpoints checked for
prior work on the 30 pages. Linux yielded immediately after `leaf-0146`,
issued a release with SHA-256
`375b7437a96bf79f8d62c7502cc9ac1ac1efbb7dbb4712ae76e70ee7a9873445`
and resumed at `leaf-0154`. Its first 107 positions were unchanged.

## Early helpers

The [kernel-run](kernel-run) directory holds the Python files and shell
drivers from the original job directory, including the early setup and
polynomial run. In particular, `initial.py` and `runseq.py` prepared the
input, and `stress.py`, `project_poly.py` and `check_poly.py` produced
the initial polynomial export, partition and first 57 receipts. The
regular worker completed that page. Its independent reference digest and
all 66 receipts have to pass the same reconstruction as later pages.
The other files concern tests, sampling, timing, work transfer and removal
of already checked page scratch. The [pilot](pilot) directory records
the earlier inventory and measurement helpers and the initial Linux
assignment program. Interpreter installations, the shared process slot
manager and external libraries are outside this source tree.

## Retained Linux manifests

Each list covers transferred inputs, including the portable kit and
the worker's assignment. To check code against history, use the named Git
tree for the repository files in the manifest.

| Manifest | Source |
|---|---|
| [Pilot](linux-code.sha256) | `06cbad4` with [the initial routes.py](pilot/routes.py) |
| [First redistribution](linux-balanced.sha256) | `6323a5b` |
| [Third Mac slot](linux-full.sha256) | `c701413` |
| [Point transfer](linux-tail.sha256) | `b14c420` |

The pilot used the earlier one-page Linux allocation. Its scheduling
file was recovered from two overlapping printed file ranges. Its SHA-256
matches the contemporaneous pilot manifest. The service between the
pilot and the first redistribution used the expanded allocation in
`06cbad4`. Its working manifest was replaced on redistribution.
