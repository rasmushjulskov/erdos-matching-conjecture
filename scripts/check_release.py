#!/usr/bin/env python3
"""Check the source roster, evidence metadata and optionally a new direct run.

No sign arithmetic is performed here. The data used in this check are public.
A transcript checksum detects corruption, not forgery or an incorrect runtime.
"""
from __future__ import annotations

import argparse
import contextlib
import io
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
import zipfile

ROOT = Path(__file__).resolve().parents[1]
CHORD = ROOT / "notes/chord"
sys.path.insert(0, str(CHORD / "readback"))
import attest
import logcheck

COUNT = 6061
RESULT = [f"BEGIN verify {COUNT} keys", "PASS verify w = true"]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def metadata(name):
    return json.loads((ROOT / "meta" / f"{name}.json").read_bytes())


def check_sources():
    core = metadata("lean-closure")
    imports = metadata("observed-runs")["imports"]
    audit = runpy.run_path(str(ROOT / "ci/verify-lean-core.py"))
    ordered = audit["verify_source_hashes"](core)
    graph = audit["verify_roots_cover_all_modules"](ordered, core["roots"])
    direct = set()
    for _, file in ordered:
        for line in file.read_text().splitlines():
            match = audit["IMPORT_RE"].match(line)
            if match and match[1].startswith("Mathlib."):
                direct.add(match[1])
    require(sorted(direct) == core["mathlib_direct_imports"]
            and direct <= set((ROOT / "meta/mathlib-modules.txt").read_text().splitlines()),
            "inconsistent Mathlib dependency list")
    require((ROOT / "lean-toolchain").read_text().strip() == core["toolchain"],
            "toolchain file and manifest disagree")
    closure = set()
    stack = ["Erdos1020General.DyadStatement"]
    while stack:
        mod = stack.pop()
        if mod not in closure:
            closure.add(mod)
            stack.extend(graph[mod])
    pins = ROOT / "meta/dyad.sha256"
    files = {}
    for entry in pins.read_text().splitlines():
        digest, name = entry.split("  ")
        require(re.fullmatch(r"src/(EMC|Erdos1020General)/\w+\.lean", name), name)
        mod = name[4:-5].replace("/", ".")
        require(name not in files and core["module_sha256"][mod] == digest, name)
        require(attest.digest(ROOT / name) == digest, f"source mismatch for {name}")
        files[name] = digest
    require({k[4:-5].replace("/", ".") for k in files} == closure, "incorrect verifier closure")
    require(len(files) == imports["count"] == 553, "wrong number of imports")
    require(attest.manifest(files) == attest.digest(pins) == imports["sources"],
            "inconsistent import manifest")
    require(len(imports["modules"]) == 16, "missing verifier module pin")
    for mod, digest in imports["modules"].items():
        require(files[f"src/Erdos1020General/{mod}.lean"] == digest, mod)
    return imports


def digests(option):
    assets = metadata("verification-assets")
    return [assets["archives"][name]["sha256"] for name in assets[option]]


def check_records():
    groups = logcheck.inventory()
    require(len(groups) == 30 and sum(map(len, groups.values())) == COUNT, "roster mismatch")
    roster = (ROOT / "notes/spectra/chord-roster.txt").read_text()
    require(logcheck.verify_list(roster, groups) == COUNT, "saved Lean roster differs from headers")
    checks = metadata("observed-runs")["runs"]
    require(len(checks) == 3, "missing earlier run")
    for entry, (form, option) in zip(checks, [
        ("direct", "alternative"), ("direct", "required"), ("grouped", "alternative")
    ]):
        require(entry["form"] == form and entry["archives"] == digests(option),
                "earlier run and asset digests disagree")
        require(entry["checkSigns"] == attest.digest(CHORD / "readback/CheckSigns.lean"),
                "CheckSigns.lean has changed")
        if form == "direct":
            require([entry["begin"], entry["result"]] == RESULT, "unexpected direct excerpt")
        else:
            body = ROOT / entry["body"]
            require(attest.digest(body) == entry["body_sha256"], "unexpected group data")
            logcheck.verify(body.read_text(), groups)
    return {f"{g.split('-')[1]}/{p}" for g, items in groups.items() for p in items}


def check_compact(path, names):
    assets = metadata("verification-assets")
    pin = assets["archives"][assets["required"][0]]
    require(path.stat().st_size == pin["bytes"] and attest.digest(path) == pin["sha256"],
            "compact archive size or SHA-256 mismatch")
    with zipfile.ZipFile(path) as archive:
        require(len(archive.infolist()) == pin["members"] == len(names) == COUNT
                and set(archive.namelist()) == names, "compact domain mismatch")
        require(sum(x.file_size for x in archive.infolist()) == pin["uncompressed_bytes"],
                "unexpected uncompressed length")


def payload_index(names):
    pin = metadata("verification-assets")["expanded_compact"]
    manifest = ROOT / "meta/compact-payload.sha256"
    require(pin["manifest"] == manifest.relative_to(ROOT).as_posix()
            and attest.digest(manifest) == pin["manifest_sha256"], "expansion index changed")
    files = {}
    for entry in manifest.read_text(encoding="ascii").splitlines():
        digest, name = entry.split("  ")
        require(re.fullmatch(r"[a-z]+/[cpxy](-[0-9]+)+", name) and name not in files
                and re.fullmatch(r"[0-9a-f]{64}", digest), f"invalid index line {entry!r}")
        files[name] = digest
    require(len(files) == pin["keys"] == COUNT and list(files) == sorted(names),
            "expansion index differs from the roster")
    return files, pin["bytes"]


def check_payload(directory, files, size):
    require(directory.is_dir() and not directory.is_symlink(), "invalid payload directory")
    dirs = {key.split("/")[0] for key in files}
    seen = set()
    total = 0
    for path in directory.rglob("*"):
        name = path.relative_to(directory).as_posix()
        require(not path.is_symlink(), f"symlink in expansion at {name}")
        if path.is_dir():
            require(name in dirs, f"unexpected directory {name}")
            continue
        require(name in files and path.is_file(), f"unexpected file {name}")
        require(attest.digest(path) == files[name], f"reconstructed bytes differ for {name}")
        total += path.stat().st_size
        seen.add(name)
    require(seen == set(files) and total == size, "expansion is incomplete or wrong size")


def check_original(paths):
    assets = metadata("verification-assets")
    for path, name in zip(paths, assets["alternative"], strict=True):
        pin = assets["archives"][name]
        require(path.stat().st_size == pin["bytes"] and attest.digest(path) == pin["sha256"],
                f"size or SHA-256 mismatch for {name}")
        with zipfile.ZipFile(path) as archive:
            require(len(archive.infolist()) == len(set(archive.namelist())) == pin["members"]
                    and sum(x.file_size for x in archive.infolist()) == pin["uncompressed_bytes"],
                    f"incorrect inventory in {name}")


def expected_source(paths, option):
    # Use the same inventories and comparison with git HEAD as the executable.
    # Require a fresh build and a clean clone for this particular replay protocol.
    os.environ["CHORD_FRESH"] = "1"
    require((ROOT / ".git").exists() and not (ROOT / "SOURCES.sha256").exists(),
            "run the direct check from a Git clone")
    require(not subprocess.check_output(["git", "status", "--porcelain"]), "unclean checkout")
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        attest.identity(paths)
    source = json.loads(out.getvalue().removeprefix("SOURCE "))
    require(source["commit"] is not None, "expected a clean clone with a Git commit")
    require(source["archives"] == digests(option), "archive changed during replay")
    return source


def check_direct(text, source, imports):
    require(text.startswith("SOURCE "), "expected a sealed transcript")
    body = attest.unseal(text)
    require(body == "\n".join(RESULT) + "\n", "expected the full --direct run")
    first, second, _ = text.split("\n", 2)
    require(json.loads(first.removeprefix("SOURCE ")) == source,
            "source, commit, driver, fresh mode or archive differs from this checkout")
    record = json.loads(second.removeprefix("KERNEL "))
    version = record.pop("version")
    core = metadata("lean-closure")
    require(version.startswith(f"Lean (version {core['lean']}, ")
            and f"commit {core['lean_commit']}," in version, "toolchain mismatch")
    require(record == {k: v for k, v in imports.items() if k != "version"},
            "unexpected imported sources")


def main():
    if not __debug__:
        raise SystemExit("Python assertions must be enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", nargs="?", type=Path, help="compact witness ZIP")
    parser.add_argument("--original", nargs=2, type=Path, metavar=("MAIN", "THREE"),
                        help="the two original ZIPs, in place of the compact archive")
    parser.add_argument("--payload", type=Path, metavar="DIRECTORY",
                        help="compare an expansion to the recorded compact payload digests")
    parser.add_argument("--log", type=Path, help="new CHORD_FRESH=1 direct transcript")
    args = parser.parse_args()
    if args.archive and args.original:
        parser.error("choose either the compact ZIP or --original MAIN THREE")
    if args.log and not (args.archive or args.original):
        parser.error("--log requires the input archives")
    if Path.cwd().resolve() != ROOT:
        parser.error("run this command from the repository root")
    imports = check_sources()
    names = check_records()
    files, size = payload_index(names)
    print("PASS project hashes, 553 verifier imports, 30 groups, 6061 keys and earlier records")
    if args.archive:
        check_compact(args.archive, names)
        print("PASS compact archive digest and exact set of 6061 keys")
    if args.payload:
        check_payload(args.payload, files, size)
        print(f"PASS {len(files)} expanded compact file digests, {size} bytes")
    if args.original:
        check_original(args.original)
        print("PASS both original archive digests, member counts and sizes")
    if args.log:
        source = (expected_source(args.original, "alternative") if args.original
                  else expected_source([args.archive], "required"))
        check_direct(args.log.read_bytes().decode(), source, imports)
        print("PASS fresh direct transcript matches this checkout and inputs")


if __name__ == "__main__":
    try:
        main()
    except (OSError, KeyError, ValueError, AssertionError, zipfile.BadZipFile) as exc:
        sys.exit(f"FAIL {type(exc).__name__}: {exc}")
