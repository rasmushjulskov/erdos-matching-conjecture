from pathlib import Path
import tempfile
import unittest

from init_coverage import HERE, agree, catalogue, refusals


class CoverageTests(unittest.TestCase):
    def test_definitions(self):
        declarations = catalogue(HERE / "init-544.jsonl")
        for f in ("gcd", "land", "xor"):
            kind, sig, body = declarations[("Nat", f)]
            self.assertEqual(kind, "def")
            self.assertTrue(agree((kind, sig, body), (kind, sig, body)))
            for other in (
                ("axiom", sig, body),
                (kind, sig, "a" * 64),
                (kind, "b" * 64, body),
            ):
                self.assertFalse(agree((kind, sig, body), other))

    def test_only_a_theorem_can_be_assumed(self):
        thm = ("thm", "type", "proof")
        self.assertTrue(agree(thm, ("axiom", "type", "placeholder")))
        for changed in (
            ("axiom", "wrong", "placeholder"),
            ("thm", "type", "other proof"),
            ("def", "type", "proof"),
        ):
            self.assertFalse(agree(thm, changed))

    def test_changed_fresh_input(self):
        with tempfile.TemporaryDirectory() as name:
            path = Path(name) / "init.catalog"
            path.write_bytes((HERE / "init-544.jsonl").read_bytes()[:-1])
            with self.assertRaisesRegex(ValueError, "fresh Init"):
                catalogue(path)

    def test_report_includes_unsealed_failures(self):
        with tempfile.TemporaryDirectory() as name:
            root = Path(name)
            self.assertEqual(refusals(root), {})
            files = ["proof/a/split.json", "workers/two/proof/b/0000L.failure.json"]
            for f in files:
                path = root / f
                path.parent.mkdir(parents=True)
                path.write_bytes(b"{}")
            self.assertEqual(set(refusals(root)), set(files))


if __name__ == "__main__":
    unittest.main()
