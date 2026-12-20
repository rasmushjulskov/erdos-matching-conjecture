"""Offline regression tests. The end-to-end negative tests run in ./verify cases."""

import copy
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

from audit import AXIOMS, CASES, FULL, PINS, ROOT, Failure, challenge, check_sources, config, sha
from judge import PHASES, mutations, stage, validate_verdict


class SourceTests(unittest.TestCase):
    def setUp(self):
        (ROOT / "build").mkdir(exist_ok=True)
        temp = tempfile.TemporaryDirectory(dir=ROOT / "build")
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        for name in (*PINS["sha256"], "verify", "audit.py", "kernels.py", "judge.py", "pins.json",
                     "Solution.lean", "comparator.json", "full/comparator.json"):
            dest = self.root / name
            dest.parent.mkdir(exist_ok=True)
            shutil.copyfile(ROOT / name, dest)

    def invoke(self, *args, expected=0):
        proc = subprocess.run([sys.executable, "-B", "-O", "verify", *args], cwd=self.root,
                              text=True, capture_output=True)
        self.assertEqual(proc.returncode, expected, proc.stdout + proc.stderr)
        return proc.stdout + proc.stderr

    def test_isolated_projects(self):
        check_sources()
        for full in (False, True):
            target = "full" if full else "cases"
            self.invoke("stage", target)
            work, = (self.root / "build").glob(f"stage-{target}-*/project")
            cfg = config(full)
            staged = (work / f"{cfg['challenge_module']}.lean").read_text()
            self.assertEqual(staged, challenge(full))
            self.assertEqual(staged.count("  sorry\n"), len(cfg["theorem_names"]))
            self.assertEqual(json.loads((work / "comparator.json").read_text()), cfg)
            self.assertFalse((work / ".lake").exists())
            self.assertNotIn("import Solution", staged)
            self.assertNotIn("import MatchingSpec", staged)
            self.assertNotIn("FormalConjecturesUtil", staged)
            self.assertIn(f'defaultTargets = ["{cfg["solution_module"]}"]', (work / "lakefile.toml").read_text())
            self.assertEqual((work / "FullSolution.lean").exists(), False)
            self.assertEqual(cfg["theorem_names"], [FULL] if full else CASES)

    def test_stale_evidence_cannot_open_full_gate(self):
        for folder in ("build/cases-old", "build/full-old", "evidence"):
            fake = self.root / folder
            fake.mkdir(parents=True)
            (fake / "result.json").write_text('{"target":"full","judgement":"accepted"}')
        for command in ("full", "status"):
            status = json.loads(self.invoke(command, expected=2))
            self.assertEqual(status["full_target"], FULL)
            self.assertIn("blocked", status["full_status"])

    def test_candidate_must_be_verified_separately(self):
        candidate = self.root / "full/FullSolution.lean"
        candidate.write_text("module\npublic import Solution\n")
        status = json.loads(self.invoke("status", expected=2))
        self.assertEqual(status["full_status"], "unverified candidate")
        self.invoke("stage", "cases")
        cases, = (self.root / "build").glob("stage-cases-*/project")
        self.assertFalse((cases / candidate.name).exists())
        candidate.write_text("module\npublic import Solution\naxiom missing : False\n")
        self.assertIn("Forbidden proof token", self.invoke("stage", "full", expected=1))
        self.invoke("stage", "cases")

    def test_full_config_cannot_reuse_case_names(self):
        path = self.root / "full/comparator.json"
        path.write_text(json.dumps({**config(True), "theorem_names": CASES}))
        self.assertIn("Unexpected configuration", self.invoke("stage", "full", expected=1))

    def test_statement_or_dependency_drift(self):
        for name in ("MatchingSpec.lean", "statement.lean.in", "full/statement.lean.in",
                     "lean-toolchain", "lakefile.toml", "lake-manifest.json"):
            file = self.root / name
            saved = file.read_bytes()
            file.write_bytes(saved + b"\n")
            self.assertIn("Pinned input changed", self.invoke("stage", "cases", expected=1))
            file.write_bytes(saved)

    def test_untrusted_config(self):
        file = self.root / "comparator.json"
        cfg = config()
        for patch in ({"theorem_names": []}, {"theorem_names": [FULL]},
                      {"external_kernels": {}}, {"permitted_axioms": ["sorryAx"]}):
            file.write_text(json.dumps({**cfg, **patch}))
            self.assertIn("Unexpected configuration", self.invoke("stage", "cases", expected=1))
        file.write_text('{"theorem_names": [],' + json.dumps(cfg)[1:])
        self.assertIn("Repeated JSON key", self.invoke("stage", "cases", expected=1))

    def test_solution_hygiene(self):
        file = self.root / "Solution.lean"
        for fragment in ("import Challenge", "axiom bad : False", "theorem bad : False := by sorry",
                         "example : True := by native_decide", "opaque unexamined : Nat"):
            file.write_text("module\n" + fragment + "\n")
            self.assertIn("Forbidden proof token", self.invoke("stage", "cases", expected=1))
        file.unlink()
        file.symlink_to("MatchingSpec.lean")
        self.assertIn("regular file", self.invoke("stage", "cases", expected=1))


class VerdictTests(unittest.TestCase):
    def setUp(self):
        self.cfg = {**config(), "external_kernels": {"nanoda": ["x"], "con-ron": ["y"]}}
        self.report = {key: {"judgement": "success"} for key in PHASES}
        self.report["config"] = copy.deepcopy(self.cfg)
        self.report["kernel_reports"] = {
            k: {"judgement": "success"} for k in ("Lean default", "nanoda", "con-ron")}
        self.result = {"judgement": "accepted", "sandboxed": True, "report": self.report}

    def test_missing_replay_or_sandbox(self):
        validate_verdict(self.result, 0, self.cfg, True)
        with self.assertRaises(Failure):
            validate_verdict(self.result, 0, self.cfg, False)
        self.report["kernel_reports"]["nanoda"]["judgement"] = "skipped"
        with self.assertRaises(Failure):
            validate_verdict(self.result, 0, self.cfg, True)
        del self.report["kernel_reports"]["nanoda"]
        with self.assertRaises(Failure):
            validate_verdict(self.result, 0, self.cfg, True)

    def test_negative_requires_the_right_failure(self):
        expected = ("check_axioms", "Illegal axiom detected: 'Erdos1020.forbidden'")
        self.result["judgement"] = "failure"
        self.report["check_axioms"] = {"judgement": "failure", "output": {"str": {"string": expected[1]}}}
        validate_verdict(self.result, 1, self.cfg, True, expected)
        with self.assertRaises(Failure):
            validate_verdict(self.result, 2, self.cfg, True, expected)
        with self.assertRaises(Failure):
            validate_verdict(self.result, 1, self.cfg, True, ("check_axioms", "other"))
        self.report["build_solution"]["judgement"] = "failure"
        with self.assertRaises(Failure):
            validate_verdict(self.result, 1, self.cfg, True, expected)

    def test_wrong_target(self):
        self.report["config"]["theorem_names"] = [FULL]
        with self.assertRaises(Failure):
            validate_verdict(self.result, 0, self.cfg, True)


class EvidenceTests(unittest.TestCase):
    """Detect stale documentation. Saved records never supply a fresh verification verdict."""

    def evidence(self, name):
        return json.loads((ROOT / "evidence" / f"{name}.json").read_text())

    def test_case_records_identify_current_inputs(self):
        (ROOT / "build").mkdir(exist_ok=True)
        with tempfile.TemporaryDirectory(dir=ROOT / "build") as directory:
            project = Path(directory) / "project"
            stage(project, False)
            inputs = {path.name: sha(path.read_bytes()) for path in project.iterdir()}
        runner = {name: sha((ROOT / name).read_bytes())
                  for name in ("verify", "audit.py", "judge.py", "kernels.py", "pins.json")}
        mac, linux = self.evidence("macos"), self.evidence("linux")
        self.assertEqual(mac["export_sha256"], linux["export_sha256"])
        self.assertRegex(mac["export_sha256"], r"^[0-9a-f]{64}$")
        exits = {"leanchecker": 0, "con-ron": 0, "nanoda": 0}
        rejections = {label: expected[1] for label, _, expected in
                      mutations((ROOT / "Solution.lean").read_text())}
        self.assertEqual(set(rejections), {"weaker", "hypothesis", "axiom", "case-as-full", "definition"})
        for report, sandboxed in [(mac, False), (linux, True)]:
            self.assertEqual(report["inputs"], inputs)
            self.assertEqual(report["runner"], runner)
            self.assertEqual(report["theorems"], CASES)
            self.assertEqual(report["target"], "cases")
            self.assertEqual(report["full_conjecture"], "not verified by this run")
            self.assertEqual(report["registry"], "not submitted")
            self.assertEqual(report["upstream"], PINS["upstream"]["commit"])
            self.assertIn(PINS["lean"], report["lean"])
            self.assertEqual(report["mathlib"], PINS["mathlib"])
            self.assertIs(report["sandboxed_comparator"], sandboxed)
            self.assertEqual(report["dependency_build"], "source" if sandboxed else "targeted Mathlib cache")
            self.assertEqual(report["comparator_kernels"],
                             ["Lean default", "con-ron"] + (["nanoda"] if sandboxed else []))
            self.assertEqual(report["direct_kernel_exit_codes"], exits)
            self.assertEqual(report["controls"]["valid"], exits)
            self.assertEqual(report["controls"]["ill_typed"], {"leanchecker": 1, "con-ron": 1, "nanoda": 101})
            self.assertEqual(report["negative_tests"], rejections)
            self.assertEqual(set(report["comparator_sha256"]), {"positive", *rejections})
            self.assertEqual(set(report["axioms"]), set(CASES))
            for used in report["axioms"].values():
                self.assertLessEqual(set(used), set(AXIOMS))

    def test_archived_linux_verdicts(self):
        linux = self.evidence("linux")
        for label, digest in linux["comparator_sha256"].items():
            path = ROOT / "evidence/comparator" / f"{label}.json"
            self.assertEqual(sha(path.read_bytes()), digest)
            verdict = json.loads(path.read_text())
            self.assertIs(verdict["sandboxed"], True)
            self.assertEqual(verdict["judgement"], "accepted" if label == "positive" else "failure")
            report = verdict["report"]
            self.assertEqual(report["config"]["theorem_names"], [FULL] if label == "case-as-full" else CASES)
            if label == "positive":
                self.assertEqual(set(report["kernel_reports"]), set(linux["comparator_kernels"]))
                self.assertTrue(all(k["judgement"] == "success" for k in report["kernel_reports"].values()))
            else:
                step = "check_axioms" if label == "axiom" else "compare_statements"
                self.assertEqual(report[step]["output"]["str"]["string"], linux["negative_tests"][label])

    def test_compatibility_and_metadata_records(self):
        upstream = self.evidence("upstream")
        self.assertEqual(upstream["runner_sha256"], sha((ROOT / "check_compat.py").read_bytes()))
        self.assertEqual(upstream["upstream"], PINS["upstream"]["commit"])
        self.assertEqual(upstream["sources"]["Solution.lean"], sha((ROOT / "Solution.lean").read_bytes()))
        self.assertEqual(upstream["axioms"], self.evidence("linux")["axioms"])
        draft = self.evidence("draft")
        self.assertEqual(draft["metadata_sha256"], sha((ROOT / "formalization.yaml").read_bytes()))
        self.assertFalse(draft["full"]["solution_present"])
        self.assertEqual(draft["full"]["theorems"], [FULL])
        self.assertEqual(draft["cases"]["theorems"], CASES)


if __name__ == "__main__":
    unittest.main()
