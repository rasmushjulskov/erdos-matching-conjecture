#!/usr/bin/env python3
"""Exercise the reporting checks with synthetic in-memory records, never sign evidence."""
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_release as check


def expansion_tests():
    with TemporaryDirectory() as tmp:
        base = Path(tmp)
        shard = base / "low"
        shard.mkdir()
        one = shard / "p-4-3"
        extra = shard / "p-4-4"
        files = {"low/p-4-3": sha256(b"ok").hexdigest()}

        def reject(size=2):
            try:
                check.check_payload(base, files, size)
            except ValueError:
                return
            raise AssertionError("accepted an invalid expansion")

        reject()
        one.write_bytes(b"ok")
        check.check_payload(base, files, 2)
        reject(3)
        extra.write_bytes(b"no")
        reject()
        extra.unlink()
        one.write_bytes(b"no")
        reject()
        one.unlink()
        one.symlink_to("missing")
        reject()
        print("PASS 5 expansion rejection tests and 1 synthetic digest control")


def exercise():
    imports = check.check_sources()
    source = {"commit": "test-checkout", "archives": check.digests("required"),
              "driver": "test-driver", "fresh": True}

    def seal(s=source, k=imports, body=check.RESULT):
        text = f"SOURCE {json.dumps(s)}\nKERNEL {json.dumps(k)}\n" + "\n".join(body) + "\n"
        return text + "RECHECK " + sha256(text.encode()).hexdigest() + "\n"

    record = seal()
    check.check_direct(record, source, imports)
    bad = [
        "", "\n".join(check.RESULT), record[:-2], record + "extra\n",
        record.replace("true", "false"), seal(body=["BEGIN verify 42 keys", check.RESULT[1]]),
        seal(body=["PASS 30 groups 6061 strict signs"]), seal(body=check.RESULT * 2),
        seal(s={**source, "driver": "other"}), seal(s={**source, "fresh": False}),
        seal(s={**source, "archives": check.digests("alternative")}),
        seal(s={**source, "commit": "different"}),
        seal(k={**imports, "count": 552}), seal(k={**imports, "sources": "other"}),
        seal(k={**imports, "modules": {}}), seal(k={**imports, "version": "Lean (unknown)"}),
    ]
    for i, text in enumerate(bad):
        try:
            check.check_direct(text, source, imports)
        except ValueError:
            continue
        raise AssertionError(f"unrejected test case {i}")
    print(f"PASS {len(bad)} transcript rejection tests and 1 synthetic reporting control")


if __name__ == "__main__":
    exercise()
    expansion_tests()
