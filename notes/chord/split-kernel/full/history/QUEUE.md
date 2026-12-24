# First 422 pages on 23 December 2026

This is the historical checkpoint. The [final run](../RESULTS.md)
retained every page below and added the seven remaining proofs.

The last worker finished at 13:43 UTC. The combined check finished at
13:47 UTC. It covered all 2,704 later signs and 11,177 project modules.
It did **not** check the final two modules. Six theorems in
`StampClosing` and one in `StampTheorem` must still come from the clean
objects. The field `target` in the [snapshot](queue-422.json) identifies
the whole job. The snapshot is labelled `PARTIAL ONLY`.

| Worker | Pages | Kernel pieces | Theorems owned | Later signs | NanoDa CPU seconds | Peak MB |
|---|---:|---:|---:|---:|---:|---:|
| Original | 95 | 927 | 327,974 | 481 | 20,175.989 | 6,773.34 |
| One | 108 | 878 | 369,635 | 696 | 15,288.689 | 9,428.02 |
| Two | 112 | 972 | 392,601 | 713 | 15,746.167 | 11,316.72 |
| Linux | 107 | 921 | 371,172 | 814 | 17,780.134 | 344.05 |
| Total | 422 | 3,698 | 1,461,382 | 2,704 | 68,990.979 | 11,316.72 |

The 50,341,445,108 bytes of input count the projected pieces, including
repeated declarations. CPU time and peaks cover NanoDa alone. The maximum
was on `application-004`. All 107 Linux archives agreed with their copies
on the Mac, including each page seal and the 106 service records following
the separately pinned pilot. The [comparison](../review/exchange.py)
gave digest `1ec18fd4b89edb6066b2680d3a9828031623370f7ba5cc8a37b84000cf0b94a6`.
Neither run tree contained a `split.json` or `*.failure.json` file.

The [snapshot reader](kernel-run/read_seals.py) used the composition
code at `6ebfc7e`. It reconstructed 1,652,903 declarations and 75,727
dependency edges, including 1,838,247 individual uses of imported proofs
and 59,721 rechecks. It found no cycle and no unresolved theorem name.
The only axioms were `propext`, `Classical.choice` and `Quot.sound`.
See the [revision history](README.md) for the earlier proof turns.

The [independent Init reader](../review/primitives.py) compared a fresh
catalogue of 544 declarations with 642 references including the two
extra Mac workers' copies. On the 422 distinct pages, 543 declarations
occurred 144,891 times, with zero disagreements. Only `Nat.xor` was
absent. The [independent receipt reader](../review/receipts.py) matched
the seven available clean jobs. Both checks must be repeated at the end.
These checks do not cover the separate Formal Conjectures comparison.

## Preserving these exact results

The canonical digest of the page seals is
`f7e59f5324022ee18f72826f7b7ddc0e78dea5d0edfcd524185f47210feda3e3`.
The original snapshot had SHA-256
`06b87e58a230fd929d6ff5298a0278ccdf6bd9066d3e6376b898d49aa3ae0c73`.
The stored copy is formatted for reading. The provenance check [prefix.py](../review/prefix.py)
compares each page with that snapshot. For this run only, use the commands
below from the repository root. The second requires the completed composition.

```sh
X=notes/chord/split-kernel/full
K=build/kernel-run
python3 -B -S "$X/review/prefix.py" "$K"
python3 -B -S "$X/review/prefix.py" "$K" --after
```

An independent run has different timings in its receipts and is expected
to have different seal digests. The [verification commands](../README.md)
apply to that case.
