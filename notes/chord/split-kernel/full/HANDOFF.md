# Sharing a bounded check between machines

No step here contacts another system. A second worker needs Python 3.11 or
later, the same private checkout, Lean 4.34.1 and the pinned Mathlib
libraries, the LeanExport source and NanoDa 0.4.31 from Lean 4.37.1,
Rust, a C compiler and a local copy of the slot manager. All commands run
from the repository root. Set these paths on each machine.

```sh
D=notes/chord/split-kernel
K=build/kernel-run
T="$HOME/.cache/erdos-1020-general/budget/turn.py"
split_slot() {
  python3 -B -S "$T" idle-split-transfer -- bash "$D/local.sh" "$@"
}
split_command() {
  tool=$1
  shift
  split_slot python3 -B -S -u "$D/full/$tool.py" "$@"
}
```

[local.sh](../local.sh) selects a single worker. On Linux, supply
`MATHLIB_PATHS` as a colon-separated library path if the default file under
`~/.cache/erdos1020-mathlib/` is absent. Set `LEAN_BIN`, `EXPORT_SOURCE` and
`NANODA_BIN` if needed. Set `NANODA_SHA256` to an independently approved digest
of the Linux checker executable. The portable worker runs the *same*
fixed plan. The executable and object stores stay outside the kit.

## Assign complete pages

Use `python3 -B -S "$D/full/status.py" "$K"` for a read-only progress
summary. Choose unstarted pages from `input/plan.json.gz`. Every page has
one owner. Keep the two final pages on the original machine. Use
`--only` to specify a subset of the plan. The final pass on the original
machine still requires every page.

On the prepared machine, with `P` pointing to the existing pilot tree, make
the kit and retain its SHA-256 separately.

```sh
split_command kit make "$K" "$P" "$K/portable.zip"
```

On the receiving machine, let `KIT` name that file and `KIT_SHA` its
independently obtained digest. Set `K` to a new scratch directory.
For example, for an assignment covering the two pages below, run

```sh
split_slot cargo build --offline --locked --release -j1 --manifest-path "$D/Cargo.toml"
split_command kit receive "$K" "$KIT" --pin "$KIT_SHA" --only leaf-1069 leaf-0274
```

This first invocation creates `objects.json.gz` listing the exact files
needed by the two pages and the exporter control. Its `files` table maps
each path relative to the import library to an assembly-store path and
digest. Provide just that subset of objects. A symlink view is sufficient.
Use either `--lib /path/to/lib` or `--assembly /path/to/assembly` on the
second invocation. Copying another complete object tree is unnecessary.

```sh
split_command kit receive "$K" "$KIT" --pin "$KIT_SHA" --only leaf-1069 leaf-0274 --lib "$LIB"
python3 -B -S -u "$D/full/driver.py" "$K" --turn "$T" --only leaf-1069 leaf-0274
split_command share send "$K" "$K/results.zip" --only leaf-1069 leaf-0274
```

Check the worker's reported platform hash independently. It covers the
NanoDa version and digest, the catalog executable, the compiled exporter
and its byte-exact control. Preserve the result archive digest separately.
The archive is limited to 500 MB. Use smaller assignments if necessary.

## Return the receipts

Use a slot between original-worker turns with `K` set back to its original
directory. `RESULT` is the transferred archive. `PIN` and `PLATFORM` are the
approved digests. Never derive approval from the archive being checked.

```sh
split_command share receive "$K" "$RESULT" --pin "$PIN" --platform "$PLATFORM" \
  --only leaf-1069 leaf-0274
split_command compose "$K" --partial
```

The importer checks exact membership, verifies the pins, reconstructs the
conditional proof ledger in staging and installs whole pages by rename. It
rejects an overlap with local work and makes a repeat of the same transfer
idempotent. The remote platform is accepted only for the precise page seals
listed in the approved transfer. A receipt still relies on the integrity
of the worker that ran NanoDa. The complete proof requires the global
composition on the original machine and the independent clean-build
comparison described in [README.md](README.md).
