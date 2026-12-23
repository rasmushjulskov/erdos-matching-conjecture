# Four workers for the same matching theorem

This is one partition of the pinned 424-page job described in [README.md](README.md).
The Linux pilot was accepted locally on 23 December 2026 at 07:53 UTC.
The [final check](RESULTS.md) matched the clean objects and combined all four workers' receipts.

## Assignment

[The current list](point-tail.tsv) gives one worker per page, the ordinal
on that worker and the number of theorem owners. [The third Mac slot
list](assignment.tsv) records an earlier allocation. [The timing
snapshot](balanced.tsv) records the first redistribution of heavy jobs.
[The earlier list](routing.tsv) records the move from one Linux pilot to
121 point pages. The two final modules always stay on the original Mac
queue.

| Worker | Pages | Theorems | Input |
|---|---:|---:|---|
| Original | 97 | 327,981 | Libraries, core, layouts, certificates and both final pages |
| One | 108 | 369,635 | Core, layouts and certificates |
| Two | 112 | 392,601 | Core, layouts, certificates and the join page |
| Linux | 107 | 371,172 | 75 point pages, 23 strips and 9 rectangles |
| Total | 424 | 1,461,389 | All reachable theorems |

The active allocation digest is
`2784e3ffcbbde745baa44583fd65eee8fb94fd08a7b2a2f4c71d7097b95d667b`.
In the first redistribution the original queue handed off 50 unstarted pages, 21 to one, 23 to two
and 6 to Linux. It received 48 unstarted leaves. The software refuses a
changed allocation or a handoff after a proof or packet has been started.
All pages can be checked in any order before composition except the last
two. Each local worker uses its own scratch and supervisor lock. The three
Mac workers share only immutable inputs and check the same pins on each
export. Their total scratch has an 8 GB guard and a free disk floor of 45 GB.

[balance.py](balance.py) uses the 08:20 UTC timing sample on 23 December.
Its fixed prefixes reserve active work and the first 23 prepared Linux
pages. Estimated occupied seconds include export and replay on the Mac
and replay on Linux. For remote work the model also charges export time
to the Mac slots. The model allows 90 minutes at two Mac slots before
the third opens. It fills the shortest eligible queue with long pages
first and uses packed points as fillers. Zero seconds means completed
at the snapshot. All costs are estimates and have no bearing on proof
credit. The Mac retains every layout and early certificate because samples
of those classes exceeded the Linux budget. The additional remote pages
are homogeneous strips with at most 1,800 owners and homogeneous rectangles
with at most 2,900 owners.

At 09:05 UTC the third Mac slot became available, about 45 minutes earlier
than the timing model allowed. Three complete layouts had taken roughly
63% of the original time estimate in aggregate. The revised list returns
twelve unprepared point pages to the Mac. They are the pages with tags
2066, 2074, ..., 2154 in steps of eight, alternating between one and two.
The Linux ordinals 1 through 107 remain unchanged. The Mac exporter had
not produced packets for the twelve pages. Both ends were checked for
earlier work before their transfer. With the new timings, this saves about
37 minutes on Linux and costs about 13 minutes on each added Mac queue.
These estimates exclude final assembly and the independent source build.

By 10:40 UTC Linux was spending 237 to 275 seconds on recent eight-sign
point pages. Similar pages took about 110 seconds on the Mac. The next
change therefore returned the final 30 untouched Linux pages to the Mac.
The original, one and two queues gained 6, 10 and 14 pages respectively.
The Linux prefix of 107 pages and all previously issued packets stayed put.
The added pages precede the two closing pages on the original queue.

The largest measured peaks on the first layouts were 11,317 MB on
`application-004` and 9,428 MB on `application-007`. Both finished before
the schedule change at 09:30 UTC. As each worker starts its next turn,
[run.py](run.py) restricts the remaining heavy layouts to one at a time,
in order 008, 005, 003 and 009. Each waits for the preceding local seal.
Other workers can use their turns for point pages. This affects timing
only. Ownership, proof groups and verification rules stay fixed.

When a clean job publishes its receipt, take one shared slot to run the
[comparison command](README.md#comparing-the-independent-rebuild).
The comparison takes its own lock in the original job directory and reads
the independent build without writing or locking there. Directories with
no receipt are ignored. Repeat for new jobs, then pass `--complete` once
all 20 are present. Only a complete comparison can admit the closing pages.

Use the environment in [HANDOFF.md](HANDOFF.md). Run these commands on a
fresh original job before starting the added workers, or use the existing
assignment in a resumed job. Use the same kit digest throughout.

```sh
X="$D/full"
mkdir -p "$K/transfers"
python3 -B -S "$X/routes.py" "$K"
for w in one two; do
  split_command kit receive "$K/workers/$w" "$K/portable.zip" \
    --pin "$KIT_SHA" --only $(cat "$K/assign/$w") --assembly "$ASSEMBLY"
done
split_command offline make "$K" "$K/transfers/leaf-1077.in" --only leaf-1077
```

Copy the pilot packet and descriptor,
assignment, job kit and source files to separate scratch on the server.
The Mac performs the Lean export and checks the digests of the exact objects
it read. Linux uses the received bytes, the pinned Rust reader and projector,
and its own NanoDa. The exporter in the packet is data for digest comparison.
The server never executes it. No copy of an assembly object store is needed.

## Linux checks

Use a single offline Cargo build with the same lock file. For the original
experiment the cache included the exact crate archives named in the lock
file. Set the target directory to `$PWD/target`. Verify the kernel executable
directly against the installed distribution, separately from any returned
archive. The original independent observations were

| File | SHA-256 |
|---|---|
| Linux NanoDa 0.4.31 in Lean 4.37.1 | `5c34d6124b19dfd23c7d0377b520893cf8adec5c23fa0c809dde9e38eb201ffe` |
| Linux catalog reader | `50aeb9ae55c9b12ee13664cd057def1e705fa9046c0ec2229facbcae49baa3d9` |
| Linux projector | `fe4638d18b2c7e7b21b372838f47c7733e8ea6bbd845260093bd9bc87d3d7575` |
| Mac exporter | `204eb13efad95e0eb7de700ec505e22b80c5e68e825b824ac77b21aef2cd86c4` |
| Kit | `a06cdb15558c635bf078662d5cc5c047beed53428b6569b69ba661d67b932327` |
| Platform | `3e458467fbd824f0ed2b17f411bd43ecb83946de6984f743948bf67d98980de3` |

The platform pin is the canonical hash of the independently approved
kernel stamp, Mac exporter digest and fixed exporter control as defined in
[peer.py](peer.py). Rebuilds can change the tool digests. A fresh worker
needs a fresh approval. Using a value from a proposed result as its own
approval would defeat this check.

```sh
export CARGO_TARGET_DIR="$PWD/target" LEAN_MEM_MB=4000 SPLIT_MAX_MB=3900
export CARGO_PROFILE_RELEASE_CODEGEN_UNITS=1
nice -n 15 cargo build --offline --locked --release -j1 --manifest-path "$D/Cargo.toml"
export NANODA_SHA256 PLATFORM_SHA256 KIT_SHA256 PROJECT_SHA256
bash "$D/local.sh" python3 -B -S -u "$X/offline.py" check "$K/workers/linux" \
    "$K/transfers/leaf-1077.in" --only leaf-1077 --kit "$K/portable.zip" \
    --kit-pin "$KIT_SHA256" --pin "$PACKET_SHA" --platform "$PLATFORM_SHA256"
```

The measured pilot checked nine pieces with 2,203 owners in 62.58 seconds
wall time. NanoDa used 52.22 CPU seconds and peaked at 185.43 decimal MB.
The Mac export measured 3,164.77 MB and 7.43 CPU seconds. The returned
archive SHA-256 was
`7c938d83f2a5ae9a2b16fcf49b1b0e017c99479f5b59446394e4d92cc92665ef`.
The importer matched the exact prior export and reconstructed the local
graph, with 507 theorem dependencies to resolve in the global composition.

## Continuing with four workers

Acquire the result pin separately on the server. Bring the receipt archive
back to the Mac as `$K/transfers/leaf-1077.zip`. Run

```sh
split_command collect "$K" linux --only leaf-1077 --pin "$RESULT_SHA" --platform "$PLATFORM_SHA256"
python3 -B -S "$X/routes.py" "$K" --extend
python3 -B -S "$X/balance.py" "$K" "$X/balanced.tsv" --install
python3 -B -S "$X/balance.py" "$K" "$X/assignment.tsv" --third-slot --install
python3 -B -S "$X/check_routes.py" "$K" --pilot-pin "$RESULT_SHA" --platform "$PLATFORM_SHA256"
```

For the last transfer use [point_tail.py](point_tail.py). Suspend further
dispatch. Run `python3 -B -S "$X/point_tail.py" "$K" mac-check` on the Mac
and the same command with `remote-check` on Linux. Let the server yield
at `stop-after-page` and leave that marker in place. Run the command with
`release` on Linux with the service stopped. Copy the resulting
`$K/assign/point-tail.release` to the same relative path on the Mac,
obtaining its SHA-256 separately from the server. Pass that digest to
`install --pin "$SHA"` on the Mac. The installer first revokes the Linux
suffix and can repeat an interrupted installation before workers begin the
new pages. Check the allocation again with `check_routes.py`. Send the
revised worker assignment to Linux and verify the input manifest there
before moving the marker aside and resuming. The two added Mac workers
can finish their current turns before taking the longer lists.

For a live change, reserve the current turns using the fixed prefixes.
Set `pause-after-turn` on both added Mac workers and `stop-after-page` in
the Linux worker directory. Resume with the new list only after those
workers yield and their inputs have been updated. Each future turn on
the original queue rereads its own list. On a resumed job use the existing
list directly. The historical allocations must never be reinstalled.
For each local worker run the following in a separate process, setting
`w` to `one` or `two`. Every turn requires its own low-priority ticket.
The original driver can finish its current turn.

```sh
python3 -B -S -u "$X/driver.py" "$K/workers/$w" --turn "$T" \
  --only $(cat "$K/assign/$w") --first $(cat "$K/assign/$w")
```

Send the updated Linux assignment and use `bash "$X/linux.sh"` in the
isolated server directory. This uses a transient user unit, one CPU, nice 15,
a 4,500 MiB cgroup memory ceiling, a 3,900 MB child limit and OOM score
adjustment 950. The worker refuses an unexpected resource configuration.
It waits for each complete input pair and stops on a host OOM kill. Check
the cause before restarting. No independent build directory or unit is used.

```sh
split_command dispatch "$K" --count 10
```

Transfer each prepared `.in` packet and matching `.json` descriptor by
atomic rename into `$K/transfers` on Linux. For each page the service runs
a fresh bounded checker. Its `ready` record appears after the returned ZIP
and seal have been written. The same launch resumes all completed pieces.
Copy finished ZIPs back in small groups. Obtain the SHA-256 list in
the same order separately on the server. On the Mac use

```sh
split_command collect "$K" linux --only $TAGS --pin $PINS --platform "$PLATFORM_SHA256"
split_command collect "$K" one --only $ONE_TAGS
split_command collect "$K" two --only $TWO_TAGS
python3 -B -S "$X/fleet.py" "$K"
```

Collect local pages only after they are sealed. Keep an interrupted batch
intact for an identical retry. The importer validates the full ledger before
publishing by rename. Only the exact transferred seals are authorized.
The progress report counts each page once. The complete reader still
requires all 424 pages, the full axiom check and the independent source binding.


## Independent checks at composition

The first Linux admission persists the operator's separate platform pin in
`assign/linux-platform.json`. All later returns must match it. Preserve this
file and each local `transfers/leaf-NNNN.json` descriptor through the final
check. The large `.in` packets are disposable scratch after receipt.
The final reader computes the required worker for every page again. Mac
receipts must use the active local platform. Linux receipts must agree with
the separate Linux pin, the complete Mac export descriptor, the page seal
and the 4,000 MB limit. Staged checks in the importer still require the
external archive digest and platform pin.
