#!/usr/bin/env python3
"""Deterministic 8-shard planner, verifier, negative control, and receipt assembler
for all 6,383 external certificate witnesses.

Each shard covers one complete `(group, region_set)` unit so both strict sign checks
and complete parameter-domain coverage run independently inside every CI job.
"""

from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
COVER_PATH = ROOT / "notes/chord/exact/cover.txt"
WITNESS_MANIFEST_PATH = ROOT / "meta/witnesses.sha256"

SHARDS = [
    {
        "id": "four",
        "group": "four",
        "regions": ["low", "high", "middle", "far", "small", "medium", "large"],
        "asset": "witnesses-four.tar.gz",
    },
    {"id": "bulk-low", "group": "bulk", "regions": ["low"], "asset": "witnesses-bulk.tar.gz"},
    {"id": "bulk-high", "group": "bulk", "regions": ["high"], "asset": "witnesses-bulk.tar.gz"},
    {"id": "bulk-middle", "group": "bulk", "regions": ["middle"], "asset": "witnesses-bulk.tar.gz"},
    {"id": "bulk-far", "group": "bulk", "regions": ["far"], "asset": "witnesses-bulk.tar.gz"},
    {"id": "star-small", "group": "star", "regions": ["small"], "asset": "witnesses-star.tar.gz"},
    {"id": "star-medium", "group": "star", "regions": ["medium"], "asset": "witnesses-star.tar.gz"},
    {"id": "star-large", "group": "star", "regions": ["large"], "asset": "witnesses-star.tar.gz"},
]
SHARD_BY_ID = {s["id"]: s for s in SHARDS}


def load_cover(cover_path: Path = COVER_PATH) -> dict[tuple[str, str], str]:
    entries: dict[tuple[str, str], str] = {}
    for lineno, line in enumerate(cover_path.read_text(encoding="utf-8").splitlines(), 1):
        parts = line.split(None, 2)
        if len(parts) != 3:
            raise RuntimeError(f"{cover_path}:{lineno}: malformed line")
        digest, group, header = parts
        tokens = header.split()
        if len(digest) != 64 or len(tokens) < 3 or tokens[0] != "chord1":
            raise RuntimeError(f"{cover_path}:{lineno}: invalid header")
        key = (group, header)
        if key in entries:
            raise RuntimeError(f"{cover_path}:{lineno}: duplicate entry {key}")
        entries[key] = digest
    return entries


def load_witness_manifest(manifest_path: Path = WITNESS_MANIFEST_PATH) -> dict[str, str] | None:
    if not manifest_path.is_file():
        return None
    mapping: dict[str, str] = {}
    for lineno, line in enumerate(manifest_path.read_text(encoding="utf-8").splitlines(), 1):
        parts = line.split("  ", 1)
        if len(parts) != 2 or len(parts[0]) != 64:
            raise RuntimeError(f"{manifest_path}:{lineno}: malformed witness manifest line")
        digest, rel = parts
        if rel in mapping:
            raise RuntimeError(f"{manifest_path}:{lineno}: duplicate witness path {rel}")
        mapping[rel] = digest
    return mapping


def shard_expected_entries(entries: dict[tuple[str, str], str], shard: dict) -> dict[tuple[str, str], str]:
    group = shard["group"]
    regions = set(shard["regions"])
    selected: dict[tuple[str, str], str] = {}
    for (g, header), digest in entries.items():
        if g != group:
            continue
        region = header.split()[2]
        if region in regions:
            selected[(g, header)] = digest
    return selected


def cmd_plan(as_json: bool) -> int:
    entries = load_cover()
    claimed: set[tuple[str, str]] = set()
    plan_rows = []
    for shard in SHARDS:
        sub = shard_expected_entries(entries, shard)
        overlap = claimed & set(sub)
        if overlap:
            raise RuntimeError(f"Shard {shard['id']} overlaps earlier shard on {len(overlap)} entries")
        if not sub:
            raise RuntimeError(f"Shard {shard['id']} matched 0 entries in cover.txt")
        claimed.update(sub)
        plan_rows.append({**shard, "expected_files": len(sub)})

    missing = set(entries) - claimed
    if missing:
        raise RuntimeError(f"Shard plan missed {len(missing)} entries from cover.txt")

    if as_json:
        print(json.dumps({"include": plan_rows}))
    else:
        for row in plan_rows:
            print(
                f"{row['id']:12s} group={row['group']:4s} regions={','.join(row['regions']):36s} "
                f"files={row['expected_files']:4d} asset={row['asset']}"
            )
        print(f"PASS witness shard plan covers all {len(entries)} entries across {len(SHARDS)} disjoint shards.")
    return 0


def run_tamper_control(sample_file: Path) -> None:
    """Confirm exact/check.py accepts the unmodified witness and rejects a corrupted payload
    with a genuine mathematical failure (not a missing script, import error, or crash).
    """
    checker = ROOT / "notes/chord/exact/check.py"
    if not checker.is_file():
        raise RuntimeError(f"Missing exact checker script: {checker}")

    ctrl = subprocess.run(
        [sys.executable, "-S", str(checker), str(sample_file)],
        cwd=ROOT,
        capture_output=True,
        text=True,
    )
    if ctrl.returncode != 0 or "PASS " not in ctrl.stdout:
        raise RuntimeError(
            f"TAMPER CONTROL PRECHECK FAILED: exact/check.py rejected unmodified {sample_file.name} "
            f"(exit {ctrl.returncode}): {ctrl.stderr.strip()}"
        )

    raw = sample_file.read_bytes()
    nl = raw.index(b"\n")
    hdr, body = raw[: nl + 1], bytearray(raw[nl + 1 :])
    if len(body) < 8:
        raise RuntimeError(f"Unexpected tiny witness payload: {sample_file}")
    # Flip sign & exponent bits across several doubles so the certificate cannot remain valid.
    for i in range(0, min(len(body), 64), 8):
        body[i + 7] ^= 0x7F
    with tempfile.TemporaryDirectory(prefix="tamper-wtn-") as tmp:
        corrupted = Path(tmp) / sample_file.name
        corrupted.write_bytes(hdr + bytes(body))
        proc = subprocess.run(
            [sys.executable, "-S", str(checker), str(corrupted)],
            cwd=ROOT,
            capture_output=True,
            text=True,
        )
        if proc.returncode == 0:
            raise RuntimeError(f"TAMPER CONTROL FAILED: exact/check.py accepted corrupted {sample_file.name}")
        err = proc.stderr
        if not any(tok in err for tok in ("ArithmeticError", "AssertionError", "ValueError")):
            raise RuntimeError(
                f"TAMPER CONTROL FAILED: corrupted {sample_file.name} exited {proc.returncode} "
                f"without mathematical rejection diagnostics: {err.strip()}"
            )


def run_flint_shard(group: str, group_root: Path, regions: list[str]) -> float:
    """Run the python-flint/Arb standalone checker + coverage test for the selected regions."""
    t0 = time.perf_counter()
    code = (
        "import sys; from pathlib import Path; "
        "sys.path.insert(0, str(Path('notes/chord').resolve())); "
        "from flint import ctx; from standalone import check; from inventory import Cover; "
        "ctx.prec = 160; "
        "group, root, *regions = sys.argv[1:]; root = Path(root); "
        "total = 0\n"
        "for name in regions:\n"
        "    cov = Cover()\n"
        "    paths = sorted((root / name).glob('*.wtn'))\n"
        "    if not paths:\n"
        "        raise SystemExit(f'no witnesses in {name}')\n"
        "    for path in paths:\n"
        "        with path.open('rb') as f: label, shape, gap = check(f)\n"
        "        if label != name:\n"
        "            raise SystemExit(f'label mismatch: {label} != {name}')\n"
        "        cov.add(shape, gap)\n"
        "    cov.complete(name, group)\n"
        "    total += cov.count\n"
        "if {'numpy', 'scipy', 'clarabel'}.intersection(sys.modules):\n"
        "    raise SystemExit('unexpected numerical dependency loaded')\n"
        "print('PASS flint shard', group, ','.join(regions), total)\n"
    )
    proc = subprocess.run(
        [sys.executable, "-u", "-c", code, group, str(group_root), *regions],
        cwd=ROOT,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"flint checker failed on {group} {regions} (exit {proc.returncode})")
    return round(time.perf_counter() - t0, 2)


def run_stdlib_shard(group: str, group_root: Path, regions: list[str]) -> float:
    """Run the zero-dependency standard-library exact integer checker (`python3 -S`)."""
    t0 = time.perf_counter()
    cmd = [sys.executable, "-S", "-u", str(ROOT / "notes/chord/exact/verify.py"), group, str(group_root)]
    if group != "four":
        cmd.extend(regions)
    proc = subprocess.run(cmd, cwd=ROOT)
    if proc.returncode != 0:
        raise RuntimeError(f"stdlib exact checker failed on {group} {regions} (exit {proc.returncode})")
    return round(time.perf_counter() - t0, 2)


def cmd_verify_shard(shard_id: str, witnesses_dir: Path, mode: str, out_receipt: Path) -> int:
    if shard_id not in SHARD_BY_ID:
        raise RuntimeError(f"Unknown shard id: {shard_id}")
    shard = SHARD_BY_ID[shard_id]
    all_entries = load_cover()
    expected = shard_expected_entries(all_entries, shard)

    wroot = witnesses_dir / "witnesses" if (witnesses_dir / "witnesses").is_dir() else witnesses_dir
    group_root = wroot / shard["group"]
    if not group_root.is_dir():
        raise RuntimeError(f"Missing witness group directory: {group_root}")

    verified_digests: dict[str, str] = {}
    seen_keys: set[tuple[str, str]] = set()
    sample_file: Path | None = None

    for region in shard["regions"]:
        paths = sorted((group_root / region).glob("*.wtn"))
        if not paths:
            raise RuntimeError(f"No .wtn files found in {group_root / region}")
        for path in paths:
            if sample_file is None:
                sample_file = path
            raw = path.read_bytes()
            header = raw.split(b"\n", 1)[0].decode("ascii").strip()
            digest = hashlib.sha256(raw).hexdigest()
            key = (shard["group"], header)
            if key not in expected:
                raise RuntimeError(f"Unexpected witness in shard {shard_id}: {path}")
            if expected[key] != digest:
                raise RuntimeError(f"Digest mismatch on {path}: {digest} != {expected[key]}")
            seen_keys.add(key)
            verified_digests[f"witnesses/{shard['group']}/{region}/{path.name}"] = digest

    missing = set(expected) - seen_keys
    if missing:
        raise RuntimeError(f"Shard {shard_id} missing {len(missing)} expected witnesses from cover.txt")

    if sample_file is None:
        raise RuntimeError(f"Shard {shard_id} had no sample file for tamper control")
    run_tamper_control(sample_file)
    print(f"PASS tamper negative control accepted clean & rejected corrupted {sample_file.name}", flush=True)

    timings: dict[str, float] = {}
    if mode in ("flint", "both"):
        timings["flint_s"] = run_flint_shard(shard["group"], group_root, shard["regions"])
    if mode in ("stdlib", "both"):
        timings["stdlib_s"] = run_stdlib_shard(shard["group"], group_root, shard["regions"])

    receipt = {
        "shard_id": shard_id,
        "group": shard["group"],
        "regions": shard["regions"],
        "mode": mode,
        "cover_sha256": hashlib.sha256(COVER_PATH.read_bytes()).hexdigest(),
        "tamper_control": "rejected",
        "files_verified": len(verified_digests),
        "timings": timings,
        "digests": verified_digests,
    }
    out_receipt.parent.mkdir(parents=True, exist_ok=True)
    out_receipt.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"PASS shard {shard_id} ({len(verified_digests)} files, mode={mode}) -> {out_receipt}", flush=True)
    return 0


def cmd_assemble(receipts_dir: Path, expected_mode: str, out_summary: Path) -> int:
    all_entries = load_cover()
    expected_digests = Counter(all_entries.values())
    manifest_map = load_witness_manifest()
    cover_sha = hashlib.sha256(COVER_PATH.read_bytes()).hexdigest()

    receipt_files = sorted(receipts_dir.rglob("receipt-*.json"))
    if len(receipt_files) != len(SHARDS):
        raise RuntimeError(f"Expected {len(SHARDS)} shard receipts, found {len(receipt_files)}")

    seen_shards: set[str] = set()
    seen_paths: set[str] = set()
    observed_digests: Counter[str] = Counter()
    shard_summaries = []

    required_timings = {
        "flint": ("flint_s",),
        "stdlib": ("stdlib_s",),
        "both": ("flint_s", "stdlib_s"),
    }[expected_mode]

    for rpath in receipt_files:
        rec = json.loads(rpath.read_text(encoding="utf-8"))
        sid = rec.get("shard_id")
        if sid not in SHARD_BY_ID or sid in seen_shards:
            raise RuntimeError(f"Invalid or duplicate shard receipt: {sid}")
        shard = SHARD_BY_ID[sid]
        if rec.get("group") != shard["group"]:
            raise RuntimeError(f"Receipt {sid} group mismatch: {rec.get('group')!r} != {shard['group']!r}")
        if rec.get("regions") != shard["regions"]:
            raise RuntimeError(f"Receipt {sid} regions mismatch: {rec.get('regions')!r} != {shard['regions']!r}")
        if rec.get("cover_sha256") != cover_sha:
            raise RuntimeError(f"Receipt {sid} used different cover.txt digest")
        if rec.get("tamper_control") != "rejected":
            raise RuntimeError(f"Receipt {sid} did not pass tamper control")
        if rec.get("mode") != expected_mode:
            raise RuntimeError(f"Receipt {sid} ran mode={rec.get('mode')!r}, expected {expected_mode!r}")

        timings = rec.get("timings")
        if not isinstance(timings, dict):
            raise RuntimeError(f"Receipt {sid} missing timings object")
        for key in required_timings:
            val = timings.get(key)
            if not isinstance(val, (int, float)) or isinstance(val, bool) or val < 0:
                raise RuntimeError(f"Receipt {sid} missing valid timing {key!r}: {val!r}")

        digests = rec.get("digests")
        if not isinstance(digests, dict):
            raise RuntimeError(f"Receipt {sid} missing digests map")
        expected_shard = shard_expected_entries(all_entries, shard)
        if len(digests) != rec.get("files_verified") or len(digests) != len(expected_shard):
            raise RuntimeError(
                f"Receipt {sid} count mismatch: digests={len(digests)}, "
                f"files_verified={rec.get('files_verified')}, expected={len(expected_shard)}"
            )

        allowed_regions = set(shard["regions"])
        for rel, dig in digests.items():
            parts = rel.split("/")
            if (
                len(parts) != 4
                or parts[0] != "witnesses"
                or parts[1] != shard["group"]
                or parts[2] not in allowed_regions
                or not parts[3].endswith(".wtn")
            ):
                raise RuntimeError(f"Receipt {sid} has out-of-shard witness path: {rel!r}")
            if rel in seen_paths:
                raise RuntimeError(f"Duplicate witness path across receipts: {rel!r}")
            if manifest_map is not None:
                if rel not in manifest_map:
                    raise RuntimeError(f"Receipt {sid} path absent from meta/witnesses.sha256: {rel!r}")
                if manifest_map[rel] != dig:
                    raise RuntimeError(f"Receipt {sid} digest mismatch vs meta/witnesses.sha256 for {rel!r}")
            seen_paths.add(rel)

        if Counter(digests.values()) != Counter(expected_shard.values()):
            raise RuntimeError(f"Receipt {sid} digest multiset does not match shard allocation in cover.txt")

        seen_shards.add(sid)
        observed_digests.update(digests.values())
        shard_summaries.append(
            {
                "shard_id": sid,
                "files_verified": rec["files_verified"],
                "mode": rec["mode"],
                "timings": timings,
            }
        )

    if seen_shards != set(SHARD_BY_ID):
        raise RuntimeError(f"Missing shards: {sorted(set(SHARD_BY_ID) - seen_shards)}")
    if observed_digests != expected_digests:
        raise RuntimeError(
            f"Verified witness digest multiset differs from cover.txt "
            f"(observed {sum(observed_digests.values())}, expected {sum(expected_digests.values())})"
        )
    if manifest_map is not None and seen_paths != set(manifest_map):
        raise RuntimeError(
            f"Verified path set differs from meta/witnesses.sha256 "
            f"(observed {len(seen_paths)}, expected {len(manifest_map)})"
        )

    summary = {
        "status": "PASS",
        "mode": expected_mode,
        "cover_sha256": cover_sha,
        "total_witnesses_verified": sum(observed_digests.values()),
        "shards": sorted(shard_summaries, key=lambda x: x["shard_id"]),
    }
    out_summary.parent.mkdir(parents=True, exist_ok=True)
    out_summary.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"PASS assembled all {len(SHARDS)} shards covering all {sum(observed_digests.values())} witnesses.")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_plan = sub.add_parser("plan", help="Validate 8-shard cover partition and print plan")
    p_plan.add_argument("--json", action="store_true", help="Output GitHub Actions matrix JSON")

    p_ver = sub.add_parser("verify-shard", help="Verify one shard against cover.txt and write receipt")
    p_ver.add_argument("--shard", required=True, choices=list(SHARD_BY_ID))
    p_ver.add_argument("--witnesses", type=Path, required=True)
    p_ver.add_argument("--mode", choices=["stdlib", "flint", "both"], default="both")
    p_ver.add_argument("--out", type=Path, required=True)

    p_asm = sub.add_parser("assemble", help="Verify all 8 shard receipts cover 100% of cover.txt")
    p_asm.add_argument("--receipts-dir", type=Path, required=True)
    p_asm.add_argument("--mode", choices=["stdlib", "flint", "both"], default="both")
    p_asm.add_argument("--out", type=Path, required=True)

    args = parser.parse_args()
    if args.cmd == "plan":
        return cmd_plan(args.json)
    if args.cmd == "verify-shard":
        return cmd_verify_shard(args.shard, args.witnesses, args.mode, args.out)
    return cmd_assemble(args.receipts_dir, args.mode, args.out)


if __name__ == "__main__":
    sys.exit(main())
