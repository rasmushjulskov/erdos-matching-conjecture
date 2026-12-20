"""Generate isolated Lake inputs and check Comparator's structured verdicts."""

import json
import shutil
import subprocess

from audit import CASES, FULL, LAKE, ROOT, challenge, check_proof, config, read, require, unique

BUILD_PHASES = ("resolve_dependencies", "build_challenge", "export_challenge",
                "build_solution", "export_solution")
PHASES = (*BUILD_PHASES, "compare_statements", "check_axioms")


def stage(project, full):
    """Only copy explicitly selected sources. Never copy a .lake tree or research files."""
    project.mkdir()
    cfg = config(full)
    for name in LAKE:
        data = read(ROOT / name)
        if full and name == "lakefile.toml":
            # A bare lake build in the staged full project must require FullSolution.
            data = data.replace(b'defaultTargets = ["Solution"]', b'defaultTargets = ["FullSolution"]')
        (project / name).write_bytes(data)
    for name in ("MatchingSpec.lean", "Solution.lean"):
        (project / name).write_bytes(check_proof(ROOT / name))
    source = ROOT / "full/FullSolution.lean"
    if full and source.exists():
        (project / "FullSolution.lean").write_bytes(check_proof(source))
    (project / f"{cfg['challenge_module']}.lean").write_text(challenge(full))
    (project / "comparator.json").write_bytes(read(
        ROOT / ("full/comparator.json" if full else "comparator.json")))
    return cfg


def validate_verdict(result, code, cfg, sandboxed, rejection=None):
    """A crash, build error, skipped kernel, or unrelated rejection is never a pass."""
    require(result["sandboxed"] is sandboxed, "Wrong sandbox mode in Comparator report")
    report = result["report"]
    require(report["config"] == cfg, "Comparator ran a different configuration")
    for step in PHASES:
        if rejection and step == rejection[0]:
            message = report[step]["output"]["str"]["string"]
            require(code == 1 and result["judgement"] == "failure"
                    and report[step]["judgement"] == "failure" and message == rejection[1],
                    f"Did not reject for the expected reason at {step}")
            return message
        require(report[step]["judgement"] == "success", f"Comparator failed at {step}")
    require(not rejection and code == 0 and result["judgement"] == "accepted",
            "Missing Comparator acceptance or negative control accepted")
    kernels = report["kernel_reports"]
    require(set(kernels) == {"Lean default", *cfg["external_kernels"]}, "Missing kernel report")
    for name, check in kernels.items():
        require(check["judgement"] == "success", f"Kernel did not accept: {name}")
    return sorted(kernels)


def judge(project, logs, binaries, cfg, local, label, rejection=None):
    # Only the verifier adds kernels. The two checked-in configurations have no override.
    external = {"con-ron": [str(binaries / "con-ron"), "--jobs=1", "--verified"]}
    if not local:
        # Lake fixes NanoDa's thread count at four. The Linux runner pins the process to one CPU.
        # On macOS we run NanoDa separately with a one-thread configuration.
        external["nanoda"] = [str(binaries / "nanoda_bin")]
    private = dict(cfg, external_kernels=external)
    cfg_path = logs / f"{label}.config.json"
    cfg_path.write_text(json.dumps(private, indent=2) + "\n")
    cmd = [binaries / "lake", "comparator", "--config", cfg_path, "--json"]
    if local:
        cmd.append("--inadvisably-no-sandbox")
    proc = subprocess.run(cmd, cwd=project, capture_output=True)
    (logs / f"{label}.json").write_bytes(proc.stdout)
    (logs / f"{label}.stderr").write_bytes(proc.stderr)
    require(proc.stdout, f"Comparator did not start: {proc.stderr[-900:].decode(errors='replace')}")
    result = json.loads(proc.stdout, object_pairs_hook=unique)
    return validate_verdict(result, proc.returncode, private, not local, rejection)


def mutations(source):
    def edit(old, new):
        require(source.count(old) == 1, f"Negative control needs exactly one occurrence of {old}")
        return source.replace(old, new)

    mismatch = "Challenge and solution theorem statement do not match: "
    one = ("compare_statements", mismatch + repr(CASES[0]))
    weaker = edit("f n r 1 = max", "f n r 1 ≤ max").replace("  have hn :", "  apply le_of_eq\n  have hn :")
    extra = edit("(hrk : r * 1 - 1 ≤ n) :", "(hrk : r * 1 - 1 ≤ n) (_small : n ≤ 10) :")
    illicit = edit("open Finset", "open Finset\n\naxiom forbidden : False")
    start = illicit.index("  have hn :")
    end = illicit.index("/-- Erdős 1020 at the smallest")
    illicit = illicit[:start] + "  exact forbidden.elim\n\n" + illicit[end:]
    yield "weaker", weaker, one
    yield "hypothesis", extra, one
    yield "axiom", illicit, ("check_axioms", "Illegal axiom detected: 'Erdos1020.forbidden'")
    yield "case-as-full", edit("theorem erdos_1020_one ", "theorem erdos_1020 "), (
        "compare_statements", mismatch + repr(FULL))
    # Keep both types textually identical but replace the meaning of f on the proof side.
    cases = (ROOT / "statement.lean.in").read_text().replace(":= by\n", ":= by rfl\n")
    trivial = "module\npublic import MatchingSpec\npublic section\nnamespace Erdos1020\n"
    yield "definition", trivial + cases + "\nend Erdos1020\n", (
        "compare_statements", "Const does not match between challenge and target 'Erdos1020.f'")


def negative_tests(logs, project, binaries, local):
    """Use a separate source directory for each mutation. Only dependencies are reused."""
    source = (project / "Solution.lean").read_text()
    original = project / ".lake/packages"
    results = {}
    for label, variant, expected in mutations(source):
        full = label == "case-as-full"
        work = logs / label
        cfg = stage(work, full)
        (work / f"{cfg['solution_module']}.lean").write_text(variant)
        if label == "definition":
            spec = work / "MatchingSpec.lean"
            body = "Hypergraph.extremalNumber n r fun H ↦ ¬ H.HasHypergraphMatching k"
            answer = "max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r)"
            require(spec.read_text().count(body) == 1, "Missing f in negative control")
            spec.write_text(spec.read_text().replace(body, answer))
        (work / ".lake").mkdir()
        packages = work / ".lake/packages"
        original.rename(packages)
        try:
            results[label] = judge(work, logs, binaries, cfg, local, label, expected)
        finally:
            packages.rename(original)
            shutil.rmtree(work)
        print(f"Rejected {label} at {expected[0]}", flush=True)
    return results
