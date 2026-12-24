"""The dependency-order checker must reject invalid receipts even with fresh outer hashes."""

from hashlib import sha256
import unittest

from linear import Prefix, packed


def entry(name, kind, role, sig="1", body="2"):
    return ([name], kind, sig * 64, body * 64, role)


A = entry("a", "thm", "own")
B = entry("b", "thm", "own")
D = entry("d", "def", "full")
USE = entry("a", "axiom", "use", body="0")
RECHECK = entry("a", "thm", "repeat")


class OrderTests(unittest.TestCase):
    def checked(self, fixed=False):
        p = Prefix({}, {packed(["a"])} if fixed else set())
        p.step(0, [A, D], [])
        return p

    def test_exact_import(self):
        p = self.checked()
        self.assertEqual(p.step(1, [B, USE, D], ["a"]), [b'["b"]'])
        self.assertEqual(p.edges, 1)
        self.assertEqual(p.counts["use"], 1)

    def test_no_forward_or_missing(self):
        with self.assertRaisesRegex(ValueError, "forward"):
            Prefix({}, set()).step(0, [B, USE], ["a"])

    def test_duplicate_owner(self):
        with self.assertRaisesRegex(ValueError, "duplicate owner"):
            self.checked().step(1, [A], [])

    def test_same_piece(self):
        with self.assertRaisesRegex(ValueError, "duplicate"):
            Prefix({}, set()).step(0, [A, USE], ["a"])

    def test_no_repeat_on_ordinary_theorem(self):
        with self.assertRaisesRegex(ValueError, "repeated proof"):
            self.checked().step(1, [B, RECHECK], [])

    def test_repeated_body(self):
        self.checked(True).step(1, [B, RECHECK], [])
        with self.assertRaisesRegex(ValueError, "repeated proof"):
            self.checked(True).step(1, [B, entry("a", "thm", "repeat", body="5")], [])

    def test_no_cut_instance(self):
        with self.assertRaisesRegex(ValueError, "cut instance"):
            self.checked(True).step(1, [B, USE], ["a"])

    def test_different_assumed_type(self):
        with self.assertRaisesRegex(ValueError, "changed import"):
            self.checked().step(1, [B, entry("a", "axiom", "use", sig="5")], ["a"])

    def test_modified_definition(self):
        with self.assertRaisesRegex(ValueError, "different definition"):
            self.checked().step(1, [B, entry("d", "def", "full", body="3")], [])

    def test_not_a_proof(self):
        with self.assertRaisesRegex(ValueError, "invalid provider"):
            self.checked().step(1, [B, entry("d", "axiom", "use")], ["d"])

    def test_extra_axiom(self):
        with self.assertRaisesRegex(ValueError, "foreign axiom"):
            self.checked().step(1, [B, entry("new", "axiom", "full")], ["new"])

    def test_incomplete_permission(self):
        with self.assertRaisesRegex(ValueError, "wrong axiom list"):
            self.checked().step(1, [B, USE], [])

    def test_excess_permission(self):
        with self.assertRaisesRegex(ValueError, "wrong axiom list"):
            self.checked().step(1, [B, USE], ["a", "b"])

    def test_typed_components(self):
        first = entry(1, "thm", "own")
        second = entry("1", "thm", "own")
        p = Prefix({}, set())
        self.assertEqual(len(p.step(0, [first, second], [])), 2)
        with self.assertRaisesRegex(ValueError, "ambiguous"):
            p.step(1, [B, entry(1, "axiom", "use"), entry("1", "axiom", "use")], ["1"])

    def test_encoding_matches_direct_inventory(self):
        names = ["Quot.sound", "Classical.choice", "propext"]
        records = [([name], "axiom", "1" * 64, "2" * 64, "full") for name in names]
        initial = {packed(r[0]): r[1:4] for r in records}
        p = Prefix(initial, set())
        items = [A, D, B, entry("世界", "def", "full"), *records]
        p.step(0, items, sorted(names))
        expected = sha256(
            b"".join(packed(i[:4]) + b"\n" for i in sorted(items, key=lambda row: packed(row[0])))
        )
        self.assertEqual(p.summary()["inventory"], expected.hexdigest())


if __name__ == "__main__":
    unittest.main()
