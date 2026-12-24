# Cross-checking the source build and the second kernel

The independent review in commit
`699b6d66d7ae7b8b2d063416c40ea65318736e9c` supplied
[primitives.py](primitives.py) and [receipts.py](receipts.py).
The receipt comparison is byte-identical to that version. The sole change
to the Init comparison is the local Lean memory allowance, from
`-M3000` to `-M12000`. It uses one thread.

The [historical record](../history/README.md) lists the versions used for
the proof turns. To check the four retained transfer manifests against
their Git trees, the proposed assignments and the original kit, run
`python3 -B -S "$X/check_history.py" "$K"` in the private repository.
This needs local Git history. It makes no network requests.

## Final commands

Use the [shared slot helper](../HANDOFF.md) from the repository root.
Set `PREFIX` to the Lean 4.34.1 installation and `EXPORTER` to the directory
containing `LeanExport/Basic.olean` built for that installation. Set
`REBUILD` to the independently rebuilt repository and `OBJECTS` to its
directory of completed jobs. The project code, the audit and the
independent build must be trusted to record actual executions. Run with
Python assertions enabled.

```sh
X="$D/full"
export SPLIT="$D" REBUILD
unset PYTHONOPTIMIZE
split_slot python3 -B -S "$X/review/receipts.py" \
  "$REBUILD/meta/full" "$OBJECTS" "$K"
split_slot python3 -B -S "$X/review/primitives.py" \
  "$PREFIX" "$EXPORTER" "$K" "$K/review/final"
split_slot python3 -B -S "$X/review/init_coverage.py" "$K" "$K/review/final/init.catalog"
```

The first command must report zero missing jobs and exactly 20 matching
receipts. Its third input enables the comparison with the second kernel.
The second command exports fresh declarations from Init alone. It scans
every retained page reference, including worker copies, so its count can
exceed 424. Require zero differences. Its list includes `Nat.xor`.

The last command requires a complete composition and checks the **424
distinct** sealed page references against the fresh export. It also
requires the fresh catalogue to match the separately retained
[544-declaration catalogue](init-544.jsonl). Only a theorem may appear
as a temporary assumption, with its exact signature. The full proof of
each such Init theorem must occur. The output lists every split and
failure file under the local run directory, including secondary workers.
Check the Linux worker directory separately for untransferred failures.
Any refusal must be disclosed even if successful subgroups replace it.

## Linux returns

After the Linux worker has finished, run the following in its isolated
directory, using a copy of [exchange.py](exchange.py) from this revision.
Keep the output separate from the result ZIP files.

```sh
nice -n 15 python3 -B -S exchange.py build/kernel-run > linux-results.json
```

After all 107 receipts have been imported, bring this file back and run
the next command on the Mac.

```sh
split_slot python3 -B -S "$X/review/exchange.py" "$K" --match linux-results.json
```

The two inventories must agree on every result ZIP, page seal and worker
record. The separately checked pilot has its own pin. Inspect both
refusal lists, including files outside the individual proof directories.
This comparison supplements the original independent transfer pins. Its
output alone cannot establish that the checkers ran. Use
`python3 -B -S "$X/review/check_exchange.py" "$K"` for a test on two
local copies with an invented refusal and six changes to the records.

## Partial tests

For development, `--partial` on `init_coverage.py` inspects only the pages
currently sealed at home. It gives no claim about the full proof.
`python3 -B -S "$X/review/test_coverage.py"` exercises the comparison on
changed definitions, signatures, proofs, the Init catalogue and a simulated
failure outside the main proof tree.
