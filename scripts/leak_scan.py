#!/usr/bin/env python3
"""Publication-safety scanner: detects local filesystem paths, credentials,
banned temporary/cache files, oversized binaries, and manifest drift.
"""

from __future__ import annotations

import argparse
import hashlib
import os
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
MAX_FILE_BYTES = 5 * 1024 * 1024  # 5 MiB ceiling for Git-tracked files

BANNED_FILENAMES = {
    ".DS_Store",
    ".env",
    ".env.local",
}

BANNED_EXTENSIONS = {
    ".olean",
    ".ilean",
    ".wtn",
    ".npy",
    ".npz",
    ".isk",
    ".zip",
    ".gz",
    ".zst",
}

BANNED_DIRS = {".lake", ".venv", "__pycache__", "build"}

# Constructed dynamically to keep this file free of literal path prefixes.
_USER_PREFIX = "/" + "Users" + "/"
_HOME_PREFIX = "/" + "home" + "/"

SECRET_LABELS = {"github-token", "github-pat", "aws-key", "private-key-header"}

PRIVATE_PATTERNS = [
    ("macos-user-path", re.compile(re.escape(_USER_PREFIX) + r"[A-Za-z0-9_.-]+")),
    ("linux-user-path", re.compile(re.escape(_HOME_PREFIX) + r"(?!verifier\b|runner\b)[A-Za-z0-9_.-]+")),
    ("github-token", re.compile(r"\b(?:ghp|gho|ghu|ghs|ghr)_[A-Za-z0-9]{20,}\b")),
    ("github-pat", re.compile(r"\bgithub_pat_[A-Za-z0-9_]{20,}\b")),
    ("aws-key", re.compile(r"\bAKIA[0-9A-Z]{16}\b")),
    ("private-key-header", re.compile(r"-----BEGIN [A-Z ]*PRIVATE KEY-----")),
]

TEXT_SKIP_SUFFIXES = {".cert", ".pdf", ".png", ".jpg", ".jpeg", ".gif", ".ico"}


def redact(label: str, matched: str) -> str:
    if label in SECRET_LABELS:
        return f"<redacted {label}, len={len(matched)}>"
    return repr(matched)


def check_text(rel: str, text: str) -> list[str]:
    findings: list[str] = []
    for label, pat in PRIVATE_PATTERNS:
        for match in pat.finditer(text):
            ln = text.count("\n", 0, match.start()) + 1
            findings.append(f"{rel}:{ln}: [{label}] matched {redact(label, match.group(0))}")
    return findings


def verify_manifest(root: Path, manifest_path: Path) -> list[str]:
    findings: list[str] = []
    expected: dict[str, str] = {}
    for lineno, line in enumerate(manifest_path.read_text(encoding="utf-8").splitlines(), 1):
        parts = line.split("  ", 1)
        if len(parts) != 2 or len(parts[0]) != 64:
            findings.append(f"meta/sources.sha256:{lineno}: malformed manifest line")
            continue
        digest, rel = parts
        expected[rel] = digest

    actual_files: set[str] = set()
    for dp, dn, fn in os.walk(root):
        dn[:] = [d for d in dn if d not in (".git", *BANNED_DIRS)]
        for name in fn:
            p = Path(dp) / name
            rel = p.relative_to(root).as_posix()
            if rel == "meta/sources.sha256":
                continue
            actual_files.add(rel)

    for rel in sorted(set(expected) - actual_files):
        findings.append(f"meta/sources.sha256: missing file listed in manifest: {rel}")
    for rel in sorted(actual_files - set(expected)):
        findings.append(f"meta/sources.sha256: untracked file absent from manifest: {rel}")
    for rel in sorted(set(expected) & actual_files):
        actual_sha = hashlib.sha256((root / rel).read_bytes()).hexdigest()
        if actual_sha != expected[rel]:
            findings.append(f"meta/sources.sha256: digest mismatch for {rel}")
    return findings


def scan_tree(root: Path, *, check_manifest: bool = True) -> list[str]:
    findings: list[str] = []
    for dp, dn, fn in os.walk(root):
        rel_dir = Path(dp).relative_to(root)
        for bad_d in sorted(set(dn) & BANNED_DIRS):
            findings.append(f"{(rel_dir / bad_d).as_posix()}: forbidden build/cache directory present")
        dn[:] = sorted(d for d in dn if d != ".git" and d not in BANNED_DIRS)

        for name in sorted(fn):
            p = Path(dp) / name
            rel = p.relative_to(root).as_posix()
            if p.is_symlink():
                findings.append(f"{rel}: symlink not allowed in release tree")
                continue
            if name in BANNED_FILENAMES:
                findings.append(f"{rel}: banned local/secret filename")
            if p.suffix.lower() in BANNED_EXTENSIONS:
                findings.append(f"{rel}: banned binary/archive extension {p.suffix}")
            size = p.stat().st_size
            if size > MAX_FILE_BYTES:
                findings.append(f"{rel}: file size {size} exceeds {MAX_FILE_BYTES}-byte limit")
            if p.suffix.lower() in TEXT_SKIP_SUFFIXES:
                continue
            raw = p.read_bytes()
            if b"\x00" in raw:
                findings.append(f"{rel}: unexpected binary NUL bytes in text file")
                continue
            findings.extend(check_text(rel, raw.decode("utf-8", errors="replace")))

    manifest = root / "meta/sources.sha256"
    if check_manifest and manifest.is_file():
        findings.extend(verify_manifest(root, manifest))
    return findings


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--no-manifest", action="store_true")
    args = parser.parse_args()

    findings = scan_tree(args.root.resolve(), check_manifest=not args.no_manifest)
    if findings:
        print("LEAK/PRIVACY SCAN FAILED:", file=sys.stderr)
        for item in findings:
            print("  " + item, file=sys.stderr)
        return 1
    print(f"PASS leak/privacy/manifest scan on {args.root.resolve()} (0 findings).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
