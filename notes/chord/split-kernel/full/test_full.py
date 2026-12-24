"""Small, deterministic controls for the *composition* layer. No production files."""

from pathlib import Path
import tempfile
import unittest
from compose import Graph, topological
from groups import piece_ids
from proof import check_records, store, load, key
from clean import compare_basis, summary_hashes, actual
from prepare import digest
from audit import entries, sealed
from setup import link
from budget import blocks, space
from peer import check_role
from routes import permitted
from point_tail import unstarted
from run import allowance, stagger

S = "0" * 64
T = "1" * 64
U = "2" * 64
A = ("a",)
B = ("b",)
D = ("d",)
FA = ("thm", S, T)
FB = ("thm", T, U)
HA = ("axiom", S, U)
HB = ("axiom", T, U)
FD = ("def", U, S)


class Tests(unittest.TestCase):
    def test_return_only_unstarted_points(self):
        workers = [self.root / "workers" / w for w in ("linux", "one", "two")]
        tags = ["leaf-0001", "leaf-0002"]
        unstarted(self.root, tags, workers)
        for path in [
            self.root / "transfers/leaf-0001.sent",
            self.root / "transfers/leaf-0002.json",
            workers[0] / "logs/leaf-0002.log",
            workers[1] / "active/leaf-0002",
            workers[2] / "proof/leaf-0001",
        ]:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.touch()
            with self.assertRaisesRegex(ValueError, "already started"):
                unstarted(self.root, tags, workers)
            path.unlink()
        (workers[2] / "proof/leaf-0001").symlink_to(self.root / "missing")
        with self.assertRaisesRegex(ValueError, "already started"):
            unstarted(self.root, tags, workers)

    def test_only_one_heavy_layout_at_a_time(self):
        point = "leaf-2066"
        pages = [
            dict(kind="leaf", tag=point, signs=["Erdos1020General.SignWitnessWordXConclusion"])
        ]
        plan = {"pages": pages}
        lane = [("two", "008"), ("one", "005"), ("original", "003"), ("one", "009")]
        for i, (role, n) in enumerate(lane):
            for _, m in lane[i:]:
                row = ["application-" + m, point]
                self.assertEqual(stagger(self.root, row, plan), row if n == m else [point])
            both = ["application-005", "application-009", point]
            eligible = stagger(self.root, both, plan)
            self.assertIn(point, eligible)
            if i < 3:
                self.assertNotIn("application-009", eligible)
            dest = self.root if role == "original" else self.root / "workers" / role
            folder = dest / "proof" / ("application-" + n)
            folder.mkdir(parents=True)
            (folder / "sealed.json").touch()
        self.assertEqual(stagger(self.root, [point], plan), [point])

    def test_turn_budget(self):
        for kind in ("legacy", "application"):
            self.assertEqual(allowance(kind, 540), 240)
            self.assertLess(allowance(kind, 120) + 16, 120)
        self.assertEqual(allowance("leaf", 540), 22)
        self.assertEqual(allowance("core", 540), 74)

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.model = Graph(self.root / "inventory")
        self.addCleanup(self.model.ledger.close)

    def visit(self, tag, ref, owners):
        rec, _, _, _ = check_records(ref, ref, {}, set(), owners)
        self.model.begin(ref)
        self.model.visit(dict(page=tag, piece="1", entries=rec))
        self.model.end()

    def test_reverse(self):
        self.visit("b", {A: HA, B: FB, D: FD}, {B})
        self.assertEqual(self.model.finish(False)[0]["missing"], 1)
        self.visit("a", {A: FA, D: FD}, {A})
        partial, order = self.model.finish(False)
        self.assertEqual(order, ["a/1", "b/1"])
        self.assertEqual(partial["missing"], 0)
        self.assertEqual(partial["edges"], 1)
        with self.assertRaisesRegex(ValueError, "unexpected final axioms"):
            self.model.finish(True)

    def test_prior(self):
        self.visit("a", {A: FA, D: FD}, {A})
        self.visit("b", {A: HA, B: FB, D: FD}, {B})
        self.assertEqual(self.model.finish(False)[1], ["a/1", "b/1"])

    def test_signature(self):
        self.visit("b", {A: HB, B: FB}, {B})
        with self.assertRaisesRegex(ValueError, "forward signature"):
            self.visit("a", {A: FA}, {A})

    def test_reverse_signature(self):
        self.visit("a", {A: FA}, {A})
        with self.assertRaisesRegex(ValueError, "altered imported type"):
            self.visit("b", {A: HB, B: FB}, {B})

    def test_definition(self):
        self.visit("a", {A: FA, D: FD}, {A})
        with self.assertRaisesRegex(ValueError, "changed repeated"):
            self.visit("b", {A: HA, B: FB, D: ("def", U, T)}, {B})

    def test_duplicate(self):
        self.visit("a", {A: FA}, {A})
        with self.assertRaisesRegex(ValueError, "two owners"):
            self.visit("b", {A: FA}, {A})

    def test_wrong_proof(self):
        with self.assertRaisesRegex(ValueError, "changed declaration"):
            check_records({A: ("thm", S, U)}, {A: FA}, {}, set(), {A})

    def test_absence(self):
        self.visit("b", {B: FB, A: HA}, {B})
        with self.assertRaisesRegex(ValueError, "missing theorem"):
            self.model.finish(True)

    def test_rogue(self):
        self.visit("b", {B: FB, ("extra",): HA}, {B})
        with self.assertRaisesRegex(ValueError, "missing theorem"):
            self.model.finish(True)

    def test_instance(self):
        with self.assertRaisesRegex(ValueError, "cut instance"):
            check_records({A: HA, B: FB}, {A: FA, B: FB}, {}, {A}, {B})

    def test_cycle(self):
        self.visit("a", {A: FA, B: HB}, {A})
        self.visit("b", {B: FB, A: HA}, {B})
        with self.assertRaisesRegex(ValueError, "piece cycle"):
            self.model.finish(False)
        with self.assertRaisesRegex(ValueError, "piece cycle"):
            topological({0: {0}})
        with self.assertRaisesRegex(ValueError, "missing predecessor"):
            topological({0: {1}})

    def test_empty_split(self):
        self.assertEqual(
            dict(piece_ids([[0, 1, 2]], {"0000": {}, "0000R": {}})),
            {"0000L": [0], "0000RL": [1], "0000RR": [2]},
        )
        with self.assertRaisesRegex(ValueError, "unreachable"):
            list(piece_ids([[0, 1]], {"0001": {}}))
        with self.assertRaisesRegex(ValueError, "cannot subdivide"):
            list(piece_ids([[0]], {"0000": {}}))

    def test_duplicate_name(self):
        self.assertEqual(len(entries([[["1"], *FA], [[1], *FA]])), 2)
        with self.assertRaisesRegex(ValueError, "duplicate declaration"):
            entries([[A, *FA], [A, *FA]])
        with self.assertRaisesRegex(ValueError, "bad declaration"):
            entries([[[True], *FA]])

    def test_external_budget(self):
        tree = self.root / "work"
        tree.mkdir()
        (tree / "child").mkdir()
        (tree / "link").symlink_to(self.root, target_is_directory=True)
        (tree / "file").write_bytes(b"one")
        exact = blocks(tree) + sum(blocks(p) for p in tree.iterdir())
        self.assertEqual(space(tree), exact)
        self.assertGreaterEqual(space(tree, link_reserve=65536), exact)
        (tree / "dangling").symlink_to(tree / "missing")
        self.assertEqual(space(tree), blocks(tree) + sum(blocks(p) for p in tree.iterdir()))

    def test_worker_stamps(self):
        with self.assertRaisesRegex(ValueError, "missing handoff"):
            check_role(self.root, self.root, "page", "one", {}, {})
        with self.assertRaisesRegex(ValueError, "unexpected toolchain"):
            check_role(self.root, self.root, "page", "original", {"kernel": 1}, {})
        assigned = self.root / "assign"
        assigned.mkdir()
        (assigned / "original").touch()
        with self.assertRaisesRegex(ValueError, "missing assignment"):
            permitted(self.root, {}, ())

    def test_persistence(self):
        a = self.root / "0000.json.gz"
        body = {"entries": [[list(A), *FA, "own"]]}
        h = store(a, body)
        self.assertEqual(load(a), body)
        self.assertEqual(h, digest(a))
        self.assertEqual(h, store(a, body))
        self.assertFalse(a.with_suffix(".gz.partial").exists())
        spec = dict(tag="test")
        self.assertFalse(sealed(self.root, spec, S))
        current = {"0000": h}
        store(self.root / "current.json", current)
        i = store(self.root / "input.json.gz", {"ok": 1})
        g = store(self.root / "group.json.gz", {})
        store(self.root / "reference.json.gz", {})
        store(
            self.root / "sealed.json",
            dict(
                page="test",
                plan=S,
                receipts=key(current),
                pieces=1,
                splits=key({}),
                source=i,
                group=g,
            ),
        )
        self.assertTrue(sealed(self.root, spec, S))
        a.unlink()
        with self.assertRaisesRegex(ValueError, "missing sealed receipt"):
            sealed(self.root, spec, S)

    def test_nested_import(self):
        src = self.root / "held.olean"
        src.write_bytes(b"old")
        dst = self.root / "input/lib/EMC/Held.olean"
        link(dst, src)
        link(dst, src)
        self.assertEqual(digest(dst), digest(src))
        with self.assertRaisesRegex(ValueError, "different source view"):
            link(dst, self.root / "alt.olean")

    def test_objects(self):
        src = self.root / "M.olean"
        src.write_bytes(b"old")
        old = {".olean": digest(src)}
        self.assertEqual(actual(self.root, "M", old), [str(src)])
        src.write_bytes(b"changed")
        with self.assertRaisesRegex(ValueError, "changed clean bytes"):
            actual(self.root, "M", old)
        self.assertTrue(compare_basis(old, dict(old, **{".ir": S})))
        self.assertFalse(compare_basis(old, {".olean": S}))
        row = dict(modules={"M": dict(objects={".olean": S})})
        records = {"M": dict(files=old)}
        with self.assertRaisesRegex(ValueError, "incomplete comparison"):
            summary_hashes("job", row, {}, records)
        self.assertEqual(summary_hashes("job", row, {"M": [20]}, records)["compared"], 1)


if __name__ == "__main__":
    unittest.main()
