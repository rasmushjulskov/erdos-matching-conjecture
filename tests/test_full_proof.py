"""The checks of the split build refuse altered plans, sources, objects and receipts. No Lean needed."""
import copy
import dataclasses
import io
import json
import os
import lzma
from pathlib import Path
import sys
import tarfile
import tempfile
import threading
import time
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "ci/full"))
import check  # noqa: E402
import common  # noqa: E402
import finish  # noqa: E402
import make  # noqa: E402
import plan as planning  # noqa: E402
import sources  # noqa: E402
import split  # noqa: E402

P = "Erdos1020General."
TOOLS = dict(lean="lean", mathlib="mathlib")


def graph():
    """Two shared modules, six leaves in three joins, and a root."""
    deps = {"Base": [], "Shared": ["Base"], "Root": ["JoinA", "JoinB", "JoinC"]}
    for x in "ABC":
        deps[f"Join{x}"] = [f"Leaf{x}1", f"Leaf{x}2"]
        for i in "12":
            deps[f"Leaf{x}{i}"] = ["Shared"]
    deps = {P + n: tuple(P + d for d in ds) for n, ds in deps.items()}
    table = {n: ("".join(f"import {d}\n" for d in ds) + f"theorem t{i} : True := trivial\n").encode()
             for i, (n, ds) in enumerate(deps.items())}
    for x in "ABC":     # data that is too large for Git
        table[P + f"Leaf{x}1"] += b"-- " + b"0" * make.GIT_BYTES + b"\n"
    return table, deps


class Full(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.dir = Path(self.tmp.name)
        self.table, self.deps = graph()
        facts = {n: make.look(n, data) for n, data in self.table.items()}
        self.plan = make.make(self.table, facts, dict.fromkeys(self.deps, 10), P + "Root", "t", self.dir / "archives",
                              self.dir / "tree", core_budget=100, part_budget=35, label="test")
        self.meta = self.dir / "tree/meta/full"

    def refuse(self, text, call, *args, **kw):
        with self.assertRaisesRegex(ValueError, text):
            call(*args, **kw)

    def changed(self, name, **kw):
        return dataclasses.replace(self.plan, modules=tuple(
            dataclasses.replace(m, **kw) if m.name == P + name else m for m in self.plan.modules))

    def receipts(self):
        """Results that agree with the plan, with invented objects."""
        rows = {m.name: dict(source=m.sha256, objects={".olean": common.digest(m.name.encode())}, build_s=1, replay_s=1,
                             peak_mb=1) for m in self.plan.modules}
        result = {}
        for job in {m.job for m in self.plan.modules}:
            own = {m.name for m in self.plan.of(job)}
            used = common.closure(self.plan.modules, own) - own
            result[job] = (dict(status="PASS", job=job, plan="p", tools=TOOLS, modules={n: rows[n] for n in own},
                                used={n: rows[n]["objects"] for n in used}), None)
        return copy.deepcopy(result)

    def test_plan(self):
        self.assertEqual(self.plan, common.load(self.meta))
        self.assertEqual({m.name for m in self.plan.of("core-1")}, {P + "Base", P + "Shared"})
        self.assertEqual(len(self.plan.shards), 3)
        self.assertEqual({m.name for m in self.plan.of("join")}, {P + "Root"})
        self.assertEqual({a["file"] for a in self.plan.archives.values()},
                         {f"test-part-00{i}.tar.xz" for i in (1, 2, 3)})
        self.assertEqual(planning.check_git(self.plan, self.dir / "tree"), 9)

    def test_split_stages(self):
        deps = {"a": [], "b": ["a"], "c": ["b"], "x": ["c"], "y": ["c"], "r": ["x", "y"]}
        _, job = split.split(deps, dict.fromkeys(deps, 10), "r", core_budget=20, part_budget=10)
        self.assertEqual([job[n] for n in "abcxyr"], ["core-1", "core-1", "core-2", "part-001", "part-002", "join"])
        self.refuse("cycle", split.order, {"a": ["b"], "b": ["a"]})
        self.refuse("missing", split.order, {"a": ["b"]})
        self.refuse("only module", split.split, {"a": [], "r": []}, {"a": 1, "r": 1}, "r", core_budget=1, part_budget=1)

    def test_plan_refuses(self):
        for text, plan in {
            "outside the proof": self.changed("Root", deps=(P + "JoinA", P + "JoinB")),
            "needs": self.changed("LeafA1", job="part-002", place="part-002"),
            "another job": self.changed("LeafA1", place="part-002"),
            "jobs and modules": dataclasses.replace(self.plan, shards=self.plan.shards[:-1]),
            "archives and modules": dataclasses.replace(self.plan, archives={}),
            "invalid job": dataclasses.replace(self.plan, core=("core-1", "core-1")),
        }.items():
            self.refuse(text, common.validate, plan)

    def test_module_list_refuses(self):
        text = common.render(self.plan.modules)
        rows = text.splitlines(keepends=True)
        self.refuse("later module", common.parse, "".join(reversed(rows)))
        self.refuse("twice", common.parse, rows[0] * 2)
        self.refuse("malformed", common.parse, "a\tb\n")
        self.refuse("normal form", common.parse, text.replace("\t10\t", "\t010\t", 1))
        self.refuse("malformed", common.parse, text.replace(P + "Base", "../Base"))
        (self.meta / "modules.tsv").write_text(text.replace("\t10\t", "\t11\t", 1))
        self.refuse("differs", common.load, self.meta)

    def test_imports(self):
        text = "/-! import EMC.No -/\nmodule\npublic import EMC.A\nimport Mathlib.B -- x\nimport all EMC.C\n\ndef x := 1\nimport EMC.D\n"
        self.assertEqual(common.local_imports(text), ("EMC.A", "EMC.C"))

    def test_sources(self):
        root, tree = self.dir / "tree", self.dir / "tree/proof/src/Erdos1020General"
        job = next(m.job for m in self.plan.modules if m.name == P + "LeafA1")
        got = sources.collect(self.plan, job, self.dir / "archives", self.dir / "src", root)
        for m in got:
            self.assertEqual((self.dir / "src" / common.source_path(m.name)).read_bytes(), self.table[m.name])
        leaf = tree / "LeafA2.lean"
        leaf.write_bytes(self.table[P + "LeafA2"] + b"\n")
        self.refuse("mismatch", sources.collect, self.plan, job, self.dir / "archives", self.dir / "s2", root)
        self.refuse("mismatch", planning.check_git, self.plan, root)
        leaf.write_bytes(self.table[P + "LeafA2"])
        (tree / "Extra.lean").write_text("")
        self.refuse("outside the proof", planning.check_git, self.plan, root)
        leaf.unlink()
        self.refuse("0 files", sources.collect, self.plan, job, self.dir / "archives", self.dir / "s3", root)

    def test_scan(self):
        for text in ("theorem x : False := by sorry\n", "axiom x : False\n", "theorem x : True := by native_decide\n",
                     "opaque x : Nat\n"):
            with self.assertRaises(Exception, msg=text):
                sources.scan(P + "X", text.encode())
        for text in ("@[init go] def x := 1\n", "@[simp, term_elab a] theorem x : True := trivial\n",
                     "attribute [command_parser] x\n"):
            self.refuse("attribute", sources.scan, P + "X", text.encode())
        self.refuse("meta language", sources.scan, P + "X", b"theorem x : True := by_elab pure\n")
        sources.scan(P + "X", b"@[simp] theorem x : True := trivial -- @[init]\n")
        self.refuse("changed after", sources.scan, P + "NodeClose", b"theorem impossible : True := trivial\n")

    def test_archive_refuses(self):
        job = next(m.job for m in self.plan.modules if m.name == P + "LeafA1")
        wanted = [m for m in self.plan.of(job) if m.place != "git"]
        good = common.source_path(P + "LeafA1").as_posix()
        data = self.table[P + "LeafA1"]

        def pack(rows, kind=tarfile.REGTYPE):
            path = self.dir / "bad.tar.xz"
            with lzma.open(path, "wb") as out, tarfile.open(fileobj=out, mode="w|") as tar:
                for name, body in rows:
                    info = tarfile.TarInfo(name)
                    info.size, info.type, info.linkname = len(body) if kind == tarfile.REGTYPE else 0, kind, "x"
                    tar.addfile(info, io.BytesIO(body))
            return path, dict(file=path.name, bytes=path.stat().st_size, sha256=common.filehash(path))

        def read(rows, **kw):
            return list(sources.unpack(*pack(rows, **kw), wanted))

        self.assertEqual(read([(good, data)]), [(wanted[0], data)])
        self.refuse("lacks", read, [])
        self.refuse("unexpected", read, [(good, data), (good, data)])
        self.refuse("unexpected", read, [("../" + good, data)])
        self.refuse("unexpected", read, [(good, data)], kind=tarfile.SYMTYPE)
        self.refuse("length", read, [(good, data + b"x")])
        path, record = pack([(good, data)])
        self.refuse("pinned", lambda: list(sources.unpack(path, record | dict(sha256="0" * 64), wanted)))

    def test_receipts(self):
        self.assertEqual(len(finish.union(self.plan, self.receipts())), len(self.plan.modules))
        part = self.plan.shards[0]

        def altered(edit):
            r = self.receipts()
            edit(r)
            return r

        def put(job, key, value):
            return lambda r: r[job][0].update({key: value})

        first = self.plan.of(part)[0].name
        for text, edit in {
            "missing or unknown": lambda r: r.pop(part),
            "different versions": put(part, "tools", dict(lean="other", mathlib="mathlib")),
            "pinned source": lambda r: r[part][0]["modules"][first].update(source="0" * 64),
            "not checked": lambda r: r[part][0]["modules"].pop(first),
            "other modules$": lambda r: r[part][0]["modules"].update(X={}),
            "than planned": lambda r: r[part][0]["used"].pop(P + "Base"),
            "another object": lambda r: r[part][0]["used"].update({P + "Base": {".olean": "0" * 64}}),
        }.items():
            self.refuse(text, finish.union, self.plan, altered(edit))

    def test_objects(self):
        """Objects of earlier jobs count only with their receipt and byte for byte."""
        folder, receipts = self.dir / "objects", self.receipts()
        r = receipts["core-1"][0]
        for n in r["modules"]:
            p = (folder / "full-core-1/lib" / common.source_path(n)).with_suffix(".olean")
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_bytes(n.encode())
        note = folder / "full-core-1/receipt.json"
        note.write_text(json.dumps(r))
        names = set(r["modules"])

        def go(tools=TOOLS, plan="p"):
            with tempfile.TemporaryDirectory(dir=self.dir) as lib:
                return check.link(check.read_receipts(folder, plan), names, self.plan, Path(lib), tools)

        self.assertEqual(set(go()), names)
        self.refuse("another Lean", go, tools=dict(lean="x"))
        self.refuse("this plan", go, plan="q")
        p.write_bytes(b"changed")
        self.refuse("changed object", go)
        p.unlink()
        self.refuse("missing or extra", go)
        note.write_text(json.dumps(dict(r, status="FAIL")))
        self.refuse("not a result", go)

    def test_merge(self):
        one, two = "m/.lake/packages/one/.lake/build/lib/lean", "m/.lake/build/lib/lean"
        for name in (f"{one}/A/B.olean", f"{one}/A/B.olean.hash", f"{two}/C.ir", f"{two}/New.olean", "lean/Init.olean"):
            path = self.dir / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(name)
        paths = os.pathsep.join(str(self.dir / d) for d in (one, two, "lean"))
        table = self.dir / "objects.tsv"
        pin = lambda text: common.digest(text.encode())
        table.write_text(f"mathlib/A/B.olean\t{pin('another')}\nmathlib/C.ir\t{pin(two + '/C.ir')}\n"
                         f"one/A/B.olean\t{pin(one + '/A/B.olean')}\n")
        out = check.merge(paths, self.dir / "merged", self.dir / "lean", table)
        self.assertEqual({p.relative_to(out).as_posix(): p.read_text() for p in out.rglob("*") if p.is_file()},
                         {"A/B.olean": f"{one}/A/B.olean", "C.ir": f"{two}/C.ir"})      # New.olean has no pin
        (self.dir / two / "A").mkdir()
        (self.dir / two / "A/B.olean").write_text("another")
        self.refuse("two files", check.merge, paths, self.dir / "again", self.dir / "lean", table)
        (self.dir / two / "A/B.olean").write_text("changed")
        self.refuse("changed library object", check.merge, paths, self.dir / "third", self.dir / "lean", table)
        self.refuse("the compiled library of Lean", check.check_toolchain, self.dir / "lean")

    def test_release(self):
        text = "Lean (version 4.34.1, {}, commit " + "a" * 40 + ", {})"
        linux, mac = (check.release(text.format(p, "Release")) for p in ("x86_64-unknown-linux-gnu", "arm64-apple-darwin24.6.0"))
        self.assertEqual(linux, mac)
        self.assertNotEqual(linux, check.release(text.format("x86_64-unknown-linux-gnu", "Release").replace("4.34.1", "4.34.2")))
        self.assertNotEqual(linux, check.release(text.format("x86_64-unknown-linux-gnu", "Release").replace("a" * 40, "b" * 40)))
        self.refuse("unexpected Lean version", check.release, text.format("x86_64-unknown-linux-gnu", "Debug"))

    def test_axioms(self):
        good = "'a' depends on axioms: [propext,\n Quot.sound]\n'b' depends on axioms: [propext]\n"
        self.assertEqual(finish.check_axioms(["a", "b"], good), ["a", "b"])
        self.refuse("missing", finish.check_axioms, ["a", "b", "c"], good)
        self.refuse("missing", finish.check_axioms, [], "")
        self.refuse("uses", finish.check_axioms, ["a"], "'a' depends on axioms: [propext, sorryAx]")

    def test_release_texts(self):
        root = self.dir / "texts"
        for name in ("proof", "notes/chord/paper"):
            (root / name).mkdir(parents=True)
        for name in planning.TEXTS:
            (root / name).write_text("Finished.\n")
        planning.check_texts(root)
        (root / "README.md").write_text("The proof has {{modules}} modules.\n")
        self.refuse("not finished", planning.check_texts, root)
        (root / "README.md").unlink()
        self.refuse("missing", planning.check_texts, root)


class Scheduler(unittest.TestCase):
    def test_order_and_repeat(self):
        mods = [common.Module(n, "0" * 64, 1, 1, "git", "join", d) for n, d in
                (("a", ()), ("b", ("a",)), ("c", ("a",)), ("d", ("b", "c")))]
        calls = []

        class Fake:
            def module(self, m, limit):
                calls.append((m.name, limit))
                if m.name == "b" and limit == 1:
                    return None, "out of memory"
                return dict(build_s=0, replay_s=0, peak_mb=0), ""

            def kill(self):
                pass

        done = check.build(Fake(), mods, 2, 1, 9, float("inf"))
        self.assertEqual(set(done), set("abcd"))
        self.assertIn(("b", 9), calls)
        self.assertEqual(calls[-1][0], "d")
        with self.assertRaisesRegex(ValueError, "time limit"):
            check.build(Fake(), mods, 2, 1, 9, 0)

    def test_memory(self):
        names = "abcdef"
        mods = [common.Module(n, "0" * 64, 1, 1, "git", "join", ()) for n in names]
        peaks = dict(a=5, b=5, c=5, d=20, e=5)       # f was never measured
        now, most, calls, lock = set(), [], [], threading.Lock()

        class Fake:
            def module(self, m, limit):
                with lock:
                    now.add(m.name)
                    most.append(set(now))
                    calls.append((m.name, limit))
                time.sleep(0.02)
                with lock:
                    now.discard(m.name)
                return dict(build_s=0, replay_s=0, peak_mb=0), ""

            def kill(self):
                pass

        done = check.build(Fake(), mods, 4, 6, 30, float("inf"), peaks, 10)
        self.assertEqual(set(done), set(names))
        self.assertTrue(all(sum(peaks.get(n, 0) for n in group) <= 10 or group == {"d"} for group in most))
        self.assertEqual(sorted(calls), sorted((n, 30 if n == "d" else 6) for n in names))
        file = Path(tempfile.mkdtemp()) / "peaks.tsv"
        self.assertEqual(check.read_peaks(file), {})
        file.write_text("a\t5\nb\t7\n")
        self.assertEqual(check.read_peaks(file), dict(a=5, b=7))


if __name__ == "__main__":
    unittest.main()
