#!/usr/bin/env python3
"""Lexical hygiene scan of src/ and verification/, supplementary to kernel replay.

The usual denylist applies throughout. Exact source pins below cover two theorem
names, two proof-producing tactic elaborators and one local tactic macro. Even
these files are scanned token by token. A changed file requires a new review.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]

_FLAG = re.compile(
    r"\b(?:axiom|sorry|admit|sorryAx|impossible|implemented_by|csimp|extern|export|unsafe|partial|opaque|"
    r"elab|elab_rules|macro|macro_rules|syntax|syntax_cat|declare_syntax_cat|"
    r"initialize|builtin_initialize|run_cmd|run_elab|run_meta|run_tac|addDecl\w*|modifyEnv|setEnv|"
    r"bv_\w*|simproc|notation|infix[lr]?|prefix|postfix|command_elab|delab|app_unexpander|"
    r"prelude|ofReduceBool|ofReduceNat|trustCompiler|skipKernelTC|native_decide|include_str)\b"
    r"|\b(?:apply|exact|rw|simp|grind|omega|aesop|solve_by_elim)\?(?![A-Za-z0-9_])"
    r"|(?:@\s*\[|\battribute\s*\[|,)\s*(?:(?:local|scoped)\s+)?tactic\b"
    r"|#\s*(?:check_failure|reduce|eval|eval!|run_cmd|run_elab)\b"
    r"|\+\s*native\b|\bnative\s*:=|\bdebug\s*\.|\b(?:s|m|f|i|t)!"
)

_BIDI_AND_INVISIBLE = re.compile(
    r"[\u200b-\u200f\u202a-\u202e\u2060-\u206f\ufeff]"
)

_REST = (
    r"A-Za-z0-9_'!?α-κμ-ωΑ-ΟΡΤ-Ω\u03ca-\u03fb\u1f00-\u1ffe"
    r"\u2100-\u214f\U0001d49c-\U0001d59fÀ-ÖØ-öø-ſ₀-₉\u2090-\u209c"
    r"\u1d62-\u1d6a\u2c7c"
)
_OPEN = re.compile(
    r'''--|/-|r#*"|"|'(?:[^\\'\r\n]|\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.))'|«'''
)
_BLOCK = re.compile(r"/-|-/")


def masked(text: str) -> str:
    """Blank comments and literal contents while preserving offsets and line breaks."""
    segments: list[str] = []
    pos = 0
    while (hit := _OPEN.search(text, pos)) is not None:
        i = hit.start()
        segments.append(text[pos:i])
        tag = hit[0]
        j = hit.end()
        if i and tag[0] in ("'", "r") and re.fullmatch(f"[{_REST}]", text[i - 1]):
            raise ValueError(f"ambiguous adjacent literal at offset {i}")
        if tag == "--":
            j = text.find("\n", j)
            if j < 0:
                j = len(text)
        elif tag == "/-":
            level = 1
            while level:
                sub = _BLOCK.search(text, j)
                if sub is None:
                    raise ValueError(f"unclosed block comment at offset {i}")
                level += 1 if sub[0] == "/-" else -1
                j = sub.end()
        elif tag == "«":
            j = text.find("»", j)
            if j < 0:
                raise ValueError(f"unclosed quoted identifier at offset {i}")
            segments.extend((" ", text[i + 1 : j], " "))
            pos = j + 1
            continue
        elif tag == '"':
            if i and text[i - 1] == "!":
                raise ValueError(f"interpolated string at offset {i}")
            while j < len(text) and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            if j >= len(text):
                raise ValueError(f"unclosed string at offset {i}")
            j += 1
        elif tag.startswith("r"):
            close = '"' + tag[1:-1]
            k = text.find(close, j)
            if k < 0:
                raise ValueError(f"unclosed raw string at offset {i}")
            j = k + len(close)
        segments.append(re.sub(r"[^\n]+", lambda m: " " * len(m[0]), text[i:j]))
        pos = j
    segments.append(text[pos:])
    return "".join(segments)


# Keep these pins independent of the generated module manifest. Each entry
# names the entire permitted set of (line, matched token) pairs for that file.
REVIEWED = {
    # "impossible" is a theorem name, including in its #print axioms command.
    "src/Erdos1020General/RuleAll.lean": (
        "8ec8e818b0659acb4826621d55300d0af856e121caf0b7185ddb6b959f6c016c",
        ((62, "impossible"), (72, "impossible")),
    ),
    "src/Erdos1020General/DyadExclude.lean": (
        "8f966495e88da81e704b84b156f19452e026633d95841b61dbbe102c612e6dec",
        ((42, "impossible"), (58, "impossible"), (81, "impossible")),
    ),
    # code_refl submits Eq.refl. scan_rows builds proofs using the rules
    # Within.* and Scanned.*. affine_cost expands into ordinary tactic calls.
    "src/Erdos1020General/CodeReflexive.lean": (
        "eaba65586643554c9614aa648a1b09e57e3c1720a252a8ed4a32062abfc1362f",
        ((10, "elab"),),
    ),
    "src/Erdos1020General/CodeScanProof.lean": (
        "ff0637db7cf4e1138b14e9aca7738613f98d0ec64285b40c6ec233cf31b2f545",
        ((105, "elab"),),
    ),
    "src/Erdos1020General/SectionAffine.lean": (
        "ef7bdaeb4de79827129269e648638c8cd64dc8bc0af673d11d648ec805fdc7ae",
        ((21, "macro"),),
    ),
}


def check_source(name: str, raw: bytes) -> str:
    """Validate one Lean file and return its masked code."""
    text = raw.decode("utf-8")
    if "\x00" in text:
        raise ValueError(f"{name}: embedded NUL byte")
    if bad_uni := _BIDI_AND_INVISIBLE.search(text):
        ln = text.count("\n", 0, bad_uni.start()) + 1
        raise ValueError(f"{name}:{ln}: forbidden invisible/bidi character U+{ord(bad_uni[0]):04X}")
    src = masked(text)
    matches = tuple((src.count("\n", 0, m.start()) + 1, m[0]) for m in _FLAG.finditer(src))
    if name in REVIEWED:
        digest, expected = REVIEWED[name]
        if hashlib.sha256(raw).hexdigest() != digest or matches != expected:
            raise ValueError(f"{name}: source or tokens differ from lexical review pins")
    elif matches:
        ln, token = matches[0]
        raise ValueError(f"{name}:{ln}: forbidden Lean construct {token!r}")
    return src


def collect_repo_lean_files(root: Path) -> list[Path]:
    files: list[Path] = []
    for base in (root / "src", root / "verification"):
        if not base.is_dir():
            continue
        for path in sorted(base.rglob("*.lean")):
            rel = path.relative_to(root)
            if any(part in (".lake", "build", ".git") for part in rel.parts):
                continue
            files.append(path)
    return files


def scan_repo(root: Path) -> int:
    files = collect_repo_lean_files(root)
    if not files:
        raise ValueError(f"No Lean files found under {root}/src or {root}/verification")

    meta_path = root / "meta/lean-closure.json"
    if meta_path.is_file():
        meta = json.loads(meta_path.read_text(encoding="utf-8"))
        expected_src = {
            *(root / "src/EMC" / f"{m}.lean" for m in meta["emc_modules"]),
            *(root / "src/Erdos1020General" / f"{m}.lean" for m in meta["general_modules"]),
        }
        actual_src = {p for p in files if p.is_relative_to(root / "src")}
        if actual_src != expected_src:
            extra = sorted(str(p.relative_to(root)) for p in actual_src - expected_src)
            missing = sorted(str(p.relative_to(root)) for p in expected_src - actual_src)
            raise ValueError(f"src/ Lean inventory mismatch: extra={extra} missing={missing}")
        for full_name, expected_sha in meta["module_sha256"].items():
            parts = full_name.split(".")
            path = root / "src" / Path(*parts).with_suffix(".lean")
            actual_sha = hashlib.sha256(path.read_bytes()).hexdigest()
            if actual_sha != expected_sha:
                raise ValueError(f"Hash mismatch for {full_name}: {actual_sha} != {expected_sha}")

    for path in files:
        rel = path.relative_to(root).as_posix()
        check_source(rel, path.read_bytes())
        if rel in REVIEWED:
            print(f"REVIEWED {rel} {REVIEWED[rel][1]}")

    print(f"PASS lexical scan on {len(files)} Lean files (0 sorry, 0 native_decide, 0 include_str, 0 opaque).")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--file", type=Path, help="Scan a single Lean file instead of the whole repo")
    parser.add_argument("--root", type=Path, default=ROOT, help="Repository root to scan")
    args = parser.parse_args()
    try:
        if args.file:
            p = args.file.resolve()
            check_source(p.name, p.read_bytes())
            print(f"HYGIENE PASS: {p}")
            return 0
        return scan_repo(args.root.resolve())
    except ValueError as err:
        print(f"LEAN SCAN FAIL: {err}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
