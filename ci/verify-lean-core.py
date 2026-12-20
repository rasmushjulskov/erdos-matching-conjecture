#!/usr/bin/env python3
"""Clean from-source build, per-module replay, empty-environment --fresh replay,
compiler-diagnostic sorry check, and full-environment 3-axiom verification for
the entire Lean proof core (`meta/lean-closure.json`).
"""

from __future__ import annotations

import argparse
from contextlib import nullcontext
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
BUILD_MARKER = ".erdos-lean-core-build-marker"
PERMITTED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
IMPORT_RE = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import(?:\s+all)?\s+([A-Za-z0-9_.]+)")
SORRY_DIAG_RE = re.compile(r"declaration uses ['`]sorry['`]|\bsorryAx\b")
PROJECT_NAMESPACES = ("EMC", "Erdos1020General")

HEADLINE_THEOREMS = [
    ("Erdos1020General.ChordConclusion", "Erdos1020.Slice.AnalyticInput.matching"),
    ("Erdos1020General.ChordConclusion", "Erdos1020.Slice.AnalyticInput.sizes"),
    ("Erdos1020General.ChordConclusion", "Erdos1020.Slice.AnalyticInput.equality"),
    ("Erdos1020General.ChordConclusion", "Erdos1020.Slice.input_equivalence"),
    ("Erdos1020General.ChordConclusion", "Erdos1020.Slice.from_patterns"),
    ("Erdos1020General.CertConclusion", "Erdos1020.Slice.Certificate.sound"),
    ("Erdos1020General.CertConclusion", "Erdos1020.Slice.Certificate.exclude"),
    ("Erdos1020General.CertAtlas", "Erdos1020.Domains.plan_valid"),
    ("Erdos1020General.CertAtlas", "Erdos1020.Domains.complete"),
    ("Erdos1020General.CertAtlas", "Erdos1020.Domains.size"),
    ("Erdos1020General.CertRegions", "Erdos1020.Slice.Window.some"),
    ("Erdos1020General.CertRegions", "Erdos1020.Slice.covered"),
    ("Erdos1020General.CertRegions", "Erdos1020.Slice.by_pieces"),
    ("Erdos1020General.CliqueGap", "Erdos1020.Slice.Obstruction.clique_gap"),
    ("Erdos1020General.CliqueGap", "Erdos1020.Slice.gap_windows"),
    ("Erdos1020General.SelectorAverage", "Erdos1020.Selector.per_row"),
    ("Erdos1020General.SelectorAverage", "Erdos1020.Selector.average"),
]


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(cmd: list[str], *, cwd: Path, env: dict[str, str]) -> str:
    proc = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True)
    if proc.returncode != 0:
        sys.stderr.write(proc.stdout)
        sys.stderr.write(proc.stderr)
        raise RuntimeError(f"Command failed (exit {proc.returncode}): {' '.join(cmd)}")
    return proc.stdout + proc.stderr


def assert_no_project_namespaces(search_dir: Path) -> None:
    for ns in PROJECT_NAMESPACES:
        for cand in (search_dir / ns, search_dir / f"{ns}.olean"):
            if cand.exists():
                raise RuntimeError(
                    f"Unexpected project namespace artifact in dependency path: {cand}"
                )


def build_mathlib_paths(mathlib_root: Path, lean_bin: Path) -> str:
    troot = lean_bin.resolve().parents[1]
    parts: list[Path] = []
    pkg_dir = mathlib_root / ".lake/packages"
    if pkg_dir.is_dir():
        for pkg in sorted(pkg_dir.iterdir()):
            for sub in (".lake/build/lib/lean", ".lake/build/lib"):
                cand = pkg / sub
                if cand.is_dir():
                    parts.append(cand)
                    break
    for sub in (".lake/build/lib/lean", ".lake/build/lib"):
        cand = mathlib_root / sub
        if cand.is_dir():
            parts.append(cand)
            break
    else:
        raise RuntimeError(f"Mathlib build library not found under {mathlib_root}")
    parts.append(troot / "lib/lean")
    for p in parts:
        assert_no_project_namespaces(p)
    return os.pathsep.join(str(p) for p in parts)


def verify_source_hashes(meta: dict) -> list[tuple[str, Path]]:
    ordered: list[tuple[str, Path]] = []
    origin = json.loads((ROOT / "src/EMC/origin.json").read_text(encoding="utf-8"))
    for mod in meta["emc_modules"]:
        full = f"EMC.{mod}"
        path = ROOT / "src/EMC" / f"{mod}.lean"
        actual = sha256_file(path)
        if actual != meta["module_sha256"][full]:
            raise RuntimeError(f"Hash mismatch vs meta/lean-closure.json for {full}")
        if actual != origin["modules"][full]:
            raise RuntimeError(f"Hash mismatch vs src/EMC/origin.json for {full}")
        ordered.append((full, path))
    for mod in meta["general_modules"]:
        full = f"Erdos1020General.{mod}"
        path = ROOT / "src/Erdos1020General" / f"{mod}.lean"
        actual = sha256_file(path)
        if actual != meta["module_sha256"][full]:
            raise RuntimeError(f"Hash mismatch vs meta/lean-closure.json for {full}")
        ordered.append((full, path))
    return ordered


def verify_roots_cover_all_modules(
    ordered: list[tuple[str, Path]], roots: list[str]
) -> None:
    if not roots:
        raise RuntimeError("meta/lean-closure.json roots list must not be empty")
    all_mods = {mod for mod, _ in ordered}
    unknown = [r for r in roots if r not in all_mods]
    if unknown:
        raise RuntimeError(f"Unknown root modules in meta/lean-closure.json: {unknown}")

    imports: dict[str, set[str]] = {}
    for mod, src in ordered:
        deps: set[str] = set()
        for line in src.read_text(encoding="utf-8").splitlines():
            m = IMPORT_RE.match(line)
            if m and m.group(1) in all_mods:
                deps.add(m.group(1))
        imports[mod] = deps

    seen: set[str] = set()
    stack = list(roots)
    while stack:
        cur = stack.pop()
        if cur in seen:
            continue
        seen.add(cur)
        stack.extend(imports[cur] - seen)

    missing = sorted(all_mods - seen)
    if missing:
        raise RuntimeError(
            f"meta/lean-closure.json roots do not transitively cover all {len(all_mods)} "
            f"modules; missing ({len(missing)}): {missing}"
        )


def prepare_build_dir(requested: Path | None):
    if requested is None:
        return tempfile.TemporaryDirectory(prefix="erdos-lean-core-")
    build_dir = requested.resolve()
    if build_dir.exists():
        if not build_dir.is_dir():
            raise RuntimeError(f"--build-dir is not a directory: {build_dir}")
        marker = build_dir / BUILD_MARKER
        entries = list(build_dir.iterdir())
        if entries and not marker.is_file():
            raise RuntimeError(
                f"Refusing to delete non-empty directory without {BUILD_MARKER}: {build_dir}"
            )
        shutil.rmtree(build_dir)
    build_dir.mkdir(parents=True)
    (build_dir / BUILD_MARKER).write_text("erdos-matching-conjecture lean-core build\n", encoding="utf-8")
    return nullcontext(str(build_dir))


def build_audit_source(roots: list[str], all_mods: list[str]) -> str:
    imports = sorted(set(roots) | {m for m, _ in HEADLINE_THEOREMS})
    lines = ["import Lean"]
    lines.extend(f"import {m}" for m in imports)
    lines.extend(f"#print axioms {thm}" for _, thm in HEADLINE_THEOREMS)
    expected_list = ", ".join(f"`{m}" for m in all_mods)
    lines.extend(
        [
            "",
            "open Lean in",
            "#eval show CoreM Unit from do",
            "  let env ← getEnv",
            "  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]",
            f"  let expectedMods : List Name := [{expected_list}]",
            "  let mods := env.header.moduleNames",
            "  let data := env.header.moduleData",
            "  if mods.size != data.size then",
            '    throwError s!"moduleNames/moduleData size mismatch: {mods.size} != {data.size}"',
            "  let mut foundMods : Nat := 0",
            "  let mut totalDecls : Nat := 0",
            "  for target in expectedMods do",
            "    let mut seen := false",
            "    for i in [:mods.size] do",
            "      if mods[i]! == target then",
            "        seen := true",
            "        foundMods := foundMods + 1",
            "        for c in data[i]!.constNames do",
            "          match env.find? c with",
            "          | some (.axiomInfo _) =>",
            '              throwError s!"FORBIDDEN project axiom declaration {c} in {target}"',
            "          | some (.opaqueInfo _) =>",
            '              throwError s!"FORBIDDEN project opaque declaration {c} in {target}"',
            "          | _ => pure ()",
            "          let axs ← collectAxioms c",
            "          let bad := axs.toList.filter fun a => !allowed.contains a",
            "          if !bad.isEmpty then",
            '            throwError s!"FORBIDDEN axioms for {c} in {target}: {bad}"',
            "          totalDecls := totalDecls + 1",
            "    if !seen then",
            '      throwError s!"Expected project module missing from environment: {target}"',
            '  IO.println s!"ALL_PROJECT_DECLS_AUDITED {foundMods} {totalDecls}"',
        ]
    )
    return "\n".join(lines) + "\n"


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib-root", type=Path, required=True)
    parser.add_argument("--build-dir", type=Path, default=None)
    parser.add_argument("--receipt", type=Path, required=True)
    parser.add_argument("--memory-mb", type=int, default=4000)
    parser.add_argument("--skip-fresh", action="store_true")
    args = parser.parse_args()

    meta = json.loads((ROOT / "meta/lean-closure.json").read_text(encoding="utf-8"))
    if set(meta.get("permitted_axioms", [])) != PERMITTED_AXIOMS:
        raise RuntimeError(
            f"meta/lean-closure.json permitted_axioms {meta.get('permitted_axioms')} "
            f"!= hardcoded {sorted(PERMITTED_AXIOMS)}"
        )

    lean_bin = Path(shutil.which("lean") or "")
    checker_bin = Path(shutil.which("leanchecker") or "")
    if not lean_bin.is_file() or not checker_bin.is_file():
        raise RuntimeError("lean and leanchecker must be on PATH")

    env = dict(os.environ)
    env["LEAN_NUM_THREADS"] = "1"
    env.pop("LEAN_SRC_PATH", None)

    version = run([str(lean_bin), "--version"], cwd=ROOT, env=env).strip()
    if f"version {meta['lean']}," not in version or meta["lean_commit"] not in version:
        raise RuntimeError(f"Unexpected Lean version: {version}")

    mroot = args.mathlib_root.resolve()
    mhead = run(["git", "rev-parse", "HEAD"], cwd=mroot, env=env).strip()
    if mhead != meta["mathlib"]:
        raise RuntimeError(f"Unexpected Mathlib commit: {mhead} != {meta['mathlib']}")
    run(["git", "diff", "--exit-code", "HEAD", "--"], cwd=mroot, env=env)

    ordered = verify_source_hashes(meta)
    verify_roots_cover_all_modules(ordered, meta["roots"])

    available_mods = {m for m, _ in ordered}
    missing_headline_mods = sorted({m for m, _ in HEADLINE_THEOREMS} - available_mods)
    if missing_headline_mods:
        raise RuntimeError(f"Headline theorem modules missing from closure: {missing_headline_mods}")

    with prepare_build_dir(args.build_dir) as build_root_str:
        build_dir = Path(build_root_str)
        lib_dir = build_dir / "lib/lean"
        lib_dir.mkdir(parents=True, exist_ok=True)

        env["LEAN_PATH"] = f"{lib_dir}{os.pathsep}{build_mathlib_paths(mroot, lean_bin)}"

        t0 = time.perf_counter()
        olean_hashes: dict[str, str] = {}
        for mod, src in ordered:
            rel = Path(*mod.split(".")).with_suffix(".olean")
            out = lib_dir / rel
            out.parent.mkdir(parents=True, exist_ok=True)
            diag = run(
                [
                    str(lean_bin),
                    "-j1",
                    f"-M{args.memory_mb}",
                    "-s131072",
                    "-R",
                    str(ROOT / "src"),
                    "-o",
                    str(out),
                    str(src),
                ],
                cwd=ROOT,
                env=env,
            )
            if SORRY_DIAG_RE.search(diag):
                raise RuntimeError(f"Compiler reported sorry diagnostic in {mod}:\n{diag}")
            olean_hashes[mod] = sha256_file(out)
        build_s = round(time.perf_counter() - t0, 2)
        print(f"PASS compiled {len(ordered)} modules from scratch in {build_s}s", flush=True)

        t1 = time.perf_counter()
        for mod, _ in ordered:
            out = run([str(checker_bin), "-v", mod], cwd=ROOT, env=env)
            if f"replaying {mod}" not in out:
                raise RuntimeError(f"leanchecker did not confirm replay of {mod}")
        replay_s = round(time.perf_counter() - t1, 2)
        print(f"PASS per-module leanchecker -v on all {len(ordered)} modules in {replay_s}s", flush=True)

        fresh_s = None
        if not args.skip_fresh:
            t2 = time.perf_counter()
            for root_mod in meta["roots"]:
                run([str(checker_bin), "-v", "--fresh", root_mod], cwd=ROOT, env=env)
            fresh_s = round(time.perf_counter() - t2, 2)
            print(
                f"PASS empty-environment leanchecker --fresh on all {len(meta['roots'])} roots "
                f"(covering all {len(ordered)} modules) in {fresh_s}s",
                flush=True,
            )

        axioms_report: dict[str, list[str]] = {}
        all_mod_names = [m for m, _ in ordered]
        t3 = time.perf_counter()
        with tempfile.TemporaryDirectory(prefix="axiom-audit-") as tmp:
            audit_file = Path(tmp) / "AuditAxioms.lean"
            audit_file.write_text(
                build_audit_source(meta["roots"], all_mod_names),
                encoding="utf-8",
            )
            out = run(
                [str(lean_bin), "-j1", f"-M{args.memory_mb}", str(audit_file)],
                cwd=ROOT,
                env=env,
            )
            if SORRY_DIAG_RE.search(out):
                raise RuntimeError(f"Unexpected sorry diagnostic in axiom audit:\n{out}")
            for _, thm in HEADLINE_THEOREMS:
                found = re.findall(rf"^'{re.escape(thm)}' depends on axioms: \[(.*?)\]$", out, re.M)
                if f"'{thm}' does not depend on any axioms" in out.splitlines():
                    found.append("")
                if len(found) != 1:
                    raise RuntimeError(f"Missing unambiguous axiom report for {thm}\n{out}")
                used = [a.strip() for a in found[0].split(",") if a.strip()]
                extra = set(used) - PERMITTED_AXIOMS
                if extra:
                    raise RuntimeError(f"Forbidden axioms for {thm}: {sorted(extra)}")
                axioms_report[thm] = used
            walk_match = re.findall(r"^ALL_PROJECT_DECLS_AUDITED (\d+) (\d+)$", out, re.M)
            if len(walk_match) != 1:
                raise RuntimeError(f"Missing full-environment declaration audit line:\n{out}")
            audited_mods, audited_decls = int(walk_match[0][0]), int(walk_match[0][1])
            if audited_mods != len(ordered) or audited_decls <= 0:
                raise RuntimeError(
                    f"Incomplete declaration audit: {audited_mods}/{len(ordered)} modules, "
                    f"{audited_decls} declarations"
                )
        audit_s = round(time.perf_counter() - t3, 2)
        print(
            f"PASS strict 3-axiom check on all {len(HEADLINE_THEOREMS)} headline theorems and "
            f"all {audited_decls} declarations across {audited_mods} modules in {audit_s}s",
            flush=True,
        )

    receipt = {
        "status": "PASS",
        "lean_version": version,
        "mathlib_commit": mhead,
        "modules_built_and_replayed": len(ordered),
        "fresh_roots_replayed": [] if args.skip_fresh else meta["roots"],
        "all_modules_audited": audited_mods,
        "total_declarations_audited": audited_decls,
        "timings_s": {
            "build": build_s,
            "per_module_replay": replay_s,
            "fresh_replay": fresh_s,
            "axiom_audit": audit_s,
        },
        "headline_axioms": axioms_report,
        "olean_sha256": olean_hashes,
    }
    args.receipt.parent.mkdir(parents=True, exist_ok=True)
    args.receipt.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    sys.exit(main())
