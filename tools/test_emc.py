"""Small independent checks for the command-line and mathematical contracts."""

import json
import subprocess
import sys
import tempfile
import unittest
from fractions import Fraction
from itertools import combinations
from math import comb, prod
from pathlib import Path

from emc_exact import (
    b1,
    eigenvalue,
    evaluate,
    family_from_json,
    matching_oracle,
    preset,
    preset_sizes,
    residuals,
    spectrum,
    star_size,
)

ROOT = Path(__file__).resolve().parent
CASES = [(2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (4, 3), (5, 3), (4, 4)]


def cli(*args):
    return subprocess.check_output([sys.executable, ROOT / "emc", *args], text=True)


class OracleTests(unittest.TestCase):
    def test_endpoints_and_preset_formulas(self):
        for k, r in CASES:
            names = ["clique", "star", "hm", "chm"] + [f"frankl:{i}" for i in range(1, r + 1)]
            for name in names:
                with self.subTest(k=k, r=r, name=name):
                    g = preset(k, r, name)
                    h = b1(k, r, g)
                    self.assertEqual(preset_sizes(k, r, name), (len(g), len(h)))
                    if name in ("clique", "star"):
                        self.assertEqual(evaluate(k, r, len(g), len(h))["value"], 1)
                        self.assertEqual(
                            h,
                            set()
                            if name == "clique"
                            else {y for y in combinations(range(k * r - 1), r - 1) if y[0] < k - 1},
                        )

    def test_residual_zeros(self):
        for k in (3, 4, 5):
            for name in ("clique", "star"):
                g = preset(k, 3, name)
                h = b1(k, 3, g)
                values = residuals(k, 3, g, h)
                self.assertEqual(values.keys(), g)
                for x in g:
                    if name == "clique" or x[0] < k - 1 <= x[1]:
                        self.assertEqual(values[x], 0)
                    else:
                        self.assertGreater(values[x], 0)

    def test_omitting_matching_is_strict_violation(self):
        k, r = 3, 3
        g = preset(k, r, "clique")
        self.assertFalse(b1(k, r, g))
        # Every pair has full link. Accepting them all gives 1 + lambda.
        invalid = evaluate(k, r, len(g), comb(8, 2))
        self.assertTrue(invalid["violation"])
        self.assertEqual(invalid["value"], Fraction(23, 13))

    def test_pell_tie_and_intermediates(self):
        k, r, n = 648, 3, 2258
        q = k * r - 1
        self.assertEqual(comb(q, r), 1220664491)
        self.assertEqual(star_size(n, k, r), comb(q, r))
        m = 2 * k - 1
        self.assertLess(comb(m, 3) + comb(m, 2) * (n - m), comb(q, 3))
        for name in ("frankl:2", "hm", "chm"):
            self.assertGreater(evaluate(k, r, *preset_sizes(k, r, name))["slack"], 0)
        # s free centers plus a clique on (k-s)r-1 further points.
        # Full link requires a center, which also prevents a partition.
        for s in range(1, k - 1):
            a = star_size(q, s + 1, r) + comb((k - s) * r - 1, r)
            b = star_size(q, s + 1, r - 1)
            self.assertLess(evaluate(k, r, a, b)["value"], 1)

    def test_johnson_direct_action(self):
        for k, r in [(3, 2), (3, 3), (4, 3), (3, 4)]:
            q = k * r - 1
            for b in (r, r - 1):
                for j in range(r + 1):
                    # Products of differences on disjoint pairs span degree j
                    # under permutations. Compare every coordinate of Kf.
                    def harmonic(x):
                        return prod((2 * i in x) - (2 * i + 1 in x) for i in range(j))

                    for x in combinations(range(q), r):
                        outside = set(range(q)).difference(x)
                        direct = sum(harmonic(y) for y in combinations(outside, b))
                        self.assertEqual(
                            Fraction(direct, comb(q - r, b)), eigenvalue(q, r, b, j) * harmonic(x)
                        )

    def test_parseval_and_signed_contributions(self):
        for k, r in [(3, 3), (4, 3), (3, 4)]:
            q = k * r - 1
            for name in ("clique", "star", "frankl:2", "hm", "chm"):
                g = preset(k, r, name)
                h = b1(k, r, g)
                rows = list(spectrum(k, r, g, h))
                for col, family, rank in [(3, g, r), (4, h, r - 1)]:
                    self.assertTrue(all(row[col] >= 0 for row in rows))
                    self.assertEqual(
                        sum(row[col] for row in rows), Fraction(len(family), comb(q, rank))
                    )
                self.assertEqual(
                    sum(row[-1] for row in rows) * comb(q, r), sum(residuals(k, r, g, h).values())
                )

    def test_family_validation(self):
        for invalid in (
            [[0, 0, 1]],
            [[0, 1, 8]],
            [[1, 2, 3]],
            [[0, 1, 2]] * 2,
            [[False, 1, 2]],
            [[0, 1]],
            [[2, 1, 0]],
        ):
            with self.assertRaises(ValueError):
                family_from_json(3, 3, invalid)


class SearchTests(unittest.TestCase):
    def test_ilp_partition_constraints(self):
        from emc_ilp import partition_maxima

        # Relabeling the complement in increasing order preserves dominance.
        # The smallest ideal containing each proposed cut must already tile it.
        for k, r in CASES + [(3, 4), (6, 3)]:
            outside = tuple(range((k - 1) * r))
            for maxima in partition_maxima(k, r, outside):
                ideal = {
                    x
                    for x in combinations(outside, r)
                    if any(all(a <= b for a, b in zip(x, z)) for z in maxima)
                }
                self.assertIsNotNone(matching_oracle(ideal, r)(outside))

    def test_exhaust_and_every_residual(self):
        upper = list(combinations(range(8), 3))
        lower = list(combinations(range(8), 2))
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "layers"
            data = subprocess.check_output(
                [
                    ROOT / "bin/ls_search",
                    "--k",
                    "3",
                    "--r",
                    "3",
                    "--mode",
                    "exhaust",
                    "--dump",
                    path,
                ]
            )
            report = json.loads(data)
            lines = path.read_text().splitlines()
        self.assertEqual(report["count"], 2431)
        self.assertEqual(len(lines), 2431)
        self.assertEqual(report["violations"], 0)
        self.assertEqual(Fraction(report["best"]["value"]), 1)
        self.assertEqual(Fraction(report["best_non_endpoint"]["value"]), Fraction(90, 91))
        endpoints = {frozenset(preset(3, 3, name)) for name in ("clique", "star")}
        self.assertEqual(len(report["tight"]), 2)
        self.assertEqual({frozenset(family_from_json(3, 3, c)) for c in report["tight"]}, endpoints)
        seen = set()
        for line in lines:
            gs, hs = line.split()
            self.assertNotIn(gs, seen)
            seen.add(gs)
            g = family_from_json(3, 3, [list(x) for x, bit in zip(upper, gs) if bit == "1"])
            h = b1(3, 3, g)
            self.assertEqual(hs, "".join(str(int(y in h)) for y in lower))
            value = evaluate(3, 3, len(g), len(h))["value"]
            self.assertLessEqual(value, 1 if g in endpoints else Fraction(90, 91))
            self.assertTrue(all(v >= 0 for v in residuals(3, 3, g, h).values()))

    def test_base_case_report_without_residual(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "report.json"
            params = ["--k", "2", "--r", "3"]
            cli("search", *params, "--mode", "exhaust", "--out", path)
            check = json.loads(cli("check-ls", *params, "--family", path))
            self.assertEqual(check["value"], "1")
            self.assertNotIn("residual", check)

    def test_graph_counts(self):
        for k in range(2, 8):
            report = json.loads(cli("search", "--mode", "exhaust", "--k", str(k), "--r", "2"))
            self.assertEqual(report["count"], 2 ** (2 * k - 2))
            self.assertEqual(report["violations"], 0)

    def test_hill_round_trip(self):
        params = ["--k", "4", "--r", "3"]
        args = ["search", *params, "--mode", "hill", "--seed", "42", "--steps", "1200"]
        report = json.loads(cli(*args))
        self.assertEqual(report, json.loads(cli(*args)))
        self.assertEqual(report["count"], 1200)
        self.assertEqual(len(report["top"]), 5)
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "family.json"
            path.write_text(json.dumps(report["top"][0]["family"]))
            check = json.loads(cli("check-ls", *params, "--family", path, "--residual"))
            self.assertEqual(check["value"], report["top"][0]["value"])
            out = Path(tmp) / "spectrum.txt"
            cli("spectrum", *params, "--family", path, "--out", out)
            self.assertIn("R contribution", out.read_text())

    def test_missing_scipy(self):
        run = subprocess.run(
            [
                sys.executable,
                "-E",
                "-S",
                ROOT / "emc",
                "search",
                "--mode",
                "ilp",
                "--k",
                "3",
                "--r",
                "3",
            ],
            capture_output=True,
            text=True,
        )
        self.assertEqual(run.returncode, 2)
        self.assertIn("ILP requires scipy.optimize.milp", run.stderr)
        self.assertNotIn("Traceback", run.stderr)

    def test_exhaust_4_3(self):
        report = json.loads(cli("search", "--mode", "exhaust", "--k", "4", "--r", "3"))
        self.assertEqual(report["count"], 3_803_648)
        self.assertEqual(report["violations"], 0)
        self.assertEqual(report["best"]["value"], "1")
        self.assertEqual(len(report["tight"]), 2)
        self.assertEqual(report["best_non_endpoint"]["value"], "164/165")

    def test_ilp_optional(self):
        args = [ROOT / "emc", "search", "--mode", "ilp", "--k", "3", "--r", "3"]
        run = subprocess.run([sys.executable, *args], capture_output=True, text=True)
        if run.returncode == 2 and "ILP requires scipy.optimize.milp" in run.stderr:
            self.skipTest("scipy.optimize.milp unavailable")
        self.assertEqual(run.returncode, 0, run.stderr)
        report = json.loads(run.stdout)
        self.assertEqual(report["status"], "optimal (HiGHS)")
        g = family_from_json(3, 3, report)
        self.assertEqual(len(b1(3, 3, g)), report["best"]["h_size"])
        self.assertEqual(report["best"]["value"], "1")


if __name__ == "__main__":
    unittest.main()
