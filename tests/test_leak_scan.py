#!/usr/bin/env python3
"""Regression suite for `scripts/leak_scan.py`."""

from __future__ import annotations

from pathlib import Path
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import leak_scan as ls  # noqa: E402

SYNTH_GHP = "ghp_" + "A" * 36
SYNTH_PAT = "github_" + "pat_" + "11ABCDEF0123456789_" + "B" * 40
SYNTH_AWS = "AKIA" + "0123456789ABCDEF"

BAD_TEXTS = [
    ("macos-user-path", "/" + "Users" + "/alice/code/proof"),
    ("linux-user-path", "/" + "home" + "/alice/proof"),
    ("github-token", "token = " + SYNTH_GHP),
    ("github-pat", "token = " + SYNTH_PAT),
    ("aws-key", "key = " + SYNTH_AWS),
    ("private-key-header", "-----BEGIN OPENSSH " + "PRIVATE KEY-----"),
]

CLEAN_TEXTS = [
    "Linux guest home: /" + "home" + "/verifier/check",
    "GitHub runner home: /" + "home" + "/runner/work",
    "Public repo: https://github.com/rasmushjulskov/erdos-matching-conjecture",
]


def main() -> int:
    for expected_tag, text in BAD_TEXTS:
        hits = ls.check_text("sample.md", text)
        if not any(f"[{expected_tag}]" in h for h in hits):
            raise AssertionError(f"Did not catch {expected_tag} in {text!r}; got {hits}")
        if expected_tag in ls.SECRET_LABELS:
            for secret in (SYNTH_GHP, SYNTH_PAT, SYNTH_AWS, "PRIVATE KEY"):
                if any(secret in h for h in hits):
                    raise AssertionError(f"Secret value was not redacted for {expected_tag}: {hits}")

    for text in CLEAN_TEXTS:
        hits = ls.check_text("sample.md", text)
        if hits:
            raise AssertionError(f"False positive on {text!r}: {hits}")

    with tempfile.TemporaryDirectory(prefix="leak-test-") as tmp:
        root = Path(tmp)
        (root / "README.md").write_text("Clean readme\n", encoding="utf-8")
        assert ls.scan_tree(root, check_manifest=False) == []

        (root / ".env").write_text("SECRET=1\n", encoding="utf-8")
        hits = ls.scan_tree(root, check_manifest=False)
        assert any("banned local/secret filename" in h for h in hits), hits
        (root / ".env").unlink()

        (root / "bad.wtn").write_bytes(b"chord1\n")
        hits = ls.scan_tree(root, check_manifest=False)
        assert any("banned binary/archive extension" in h for h in hits), hits
        (root / "bad.wtn").unlink()

        (root / ".lake").mkdir()
        hits = ls.scan_tree(root, check_manifest=False)
        assert any("forbidden build/cache directory" in h for h in hits), hits
        (root / ".lake").rmdir()

        (root / "big.txt").write_bytes(b"a" * (ls.MAX_FILE_BYTES + 1))
        hits = ls.scan_tree(root, check_manifest=False)
        assert any("exceeds" in h for h in hits), hits

    print(f"PASS {len(BAD_TEXTS)} leak rejections (with secret redaction), {len(CLEAN_TEXTS)} clean strings, and 4 tree controls.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
