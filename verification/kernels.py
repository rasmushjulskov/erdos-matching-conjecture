"""Exercise the actual bundled checkers, including a deliberately ill-typed export."""

import json
from pathlib import Path
import re
import subprocess
import sys

from audit import AXIOMS, PINS, require, sha


def run(cmd, cwd, *, env=None, log=None):
    proc = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True)
    if log:
        log.write_bytes(proc.stdout + proc.stderr)
    require(proc.returncode == 0,
            f"{cmd[0]} exited {proc.returncode}\n{(proc.stdout + proc.stderr)[-1800:].decode(errors='replace')}")
    return proc.stdout


def toolchain(project):
    lean = Path(run(["lean", "--print-prefix"], project).decode().strip()) / "bin"
    version = run([lean / "lean", "--version"], project).decode().strip()
    require("version 4.37.1," in version and PINS["lean"] in version, f"Unexpected Lean: {version}")
    tools = ["lean", "lake", "leanchecker", "leanexport", "con-ron", "nanoda_bin"]
    for name in tools:
        require((lean / name).is_file(), f"Missing bundled {name}")
    return lean, version


def isolate(binaries, command, readable, project=None):
    """Constrain additional local diagnostics on Linux. Comparator has its own sandbox."""
    if sys.platform != "linux":
        return command
    flags = ["bwrap", "--unshare-all", "--die-with-parent", "--new-session",
             "--ro-bind", "/", "/", "--proc", "/proc", "--dev", "/dev",
             "--tmpfs", "/home", "--tmpfs", "/root", "--tmpfs", "/run/user",
             "--tmpfs", "/tmp", "--dir", "/tmp/home", "--clearenv",
             "--setenv", "HOME", "/tmp/home", "--setenv", "PATH", f"{binaries}:/usr/bin:/bin",
             "--setenv", "LEAN_NUM_THREADS", "1", "--setenv", "LEAN_MEM_MB", "4000"]
    for path in [binaries.parent, *readable]:
        flags.extend(["--ro-bind", path, path])
    if project:
        flags.extend(["--bind", project / ".lake", project / ".lake"])
    return [*flags, "--chdir", project or "/tmp", "--", *command]


def replay(binaries, export, *, reject=False):
    """Run three independent processes on exactly the same bytes, with one worker each."""
    nano_config = export.with_suffix(".json")
    nano_config.write_text(json.dumps({
        "use_stdin": False, "export_file_path": str(export),
        "permitted_axioms": AXIOMS, "unpermitted_axiom_hard_error": True,
        "num_threads": 1, "nat_extension": True, "string_extension": True,
    }))
    commands = {
        "leanchecker": [binaries / "leanchecker", "--from-export", export],
        "con-ron": [binaries / "con-ron", "--jobs=1", "--verified", export],
        "nanoda": [binaries / "nanoda_bin", nano_config],
    }
    failures = {
        "leanchecker": (1, "declaration type mismatch"),
        "con-ron": (1, "type mismatch in theorem"),
        "nanoda": (101, "assertion failed: self.def_eq"),
    }
    results = {}
    for name, cmd in commands.items():
        cmd = isolate(binaries, cmd, [export, nano_config])
        proc = subprocess.run(cmd, cwd=export.parent, capture_output=True, timeout=300)
        output = (proc.stdout + proc.stderr).decode(errors="replace")
        export.with_suffix(f".{name}.log").write_text(output)
        if reject:
            code, expected = failures[name]
            ok = proc.returncode == code and expected in output
        else:
            ok = proc.returncode == 0
            if name == "con-ron":
                ok = ok and re.search(r"^con-ron: accepted [1-9]\d* declarations \(--verified\)",
                                      output, re.M)
            if name == "leanchecker":
                ok = ok and "Lean default kernel accepts the solution" in output
        require(ok, f"Unexpected {name} result on {export.name} (exit {proc.returncode})\n{output[-800:]}")
        results[name] = proc.returncode
    return results


def controls(binaries, work, env):
    probe = work / "controls"
    probe.mkdir()
    (probe / "Probe.lean").write_text("module\npublic theorem kernel_probe : True := True.intro\n")
    run([binaries / "lean", "-j1", "-M4000", "-o", "Probe.olean", "Probe.lean"], probe)
    good = probe / "valid.ndjson"
    good.write_bytes(run([binaries / "leanexport", "Probe", "--", "Quot", "Quot.mk", "Quot.ind",
                          "Quot.lift", "kernel_probe"], probe, env=dict(env, LEAN_PATH=str(probe))))
    records = [json.loads(line) for line in good.read_bytes().splitlines()]
    names = [r["in"] for r in records if r.get("str", {}).get("str") == "kernel_probe"]
    decls = [r["thm"] for r in records if r.get("thm", {}).get("name") in names]
    require(len(names) == len(decls) == 1, "Missing control theorem")
    # Replace the proof of True with True itself. The export stays well formed.
    decls[0]["value"] = decls[0]["type"]
    bad = probe / "ill-typed.ndjson"
    bad.write_text("".join(json.dumps(r, separators=(",", ":")) + "\n" for r in records))
    return {"valid": replay(binaries, good), "ill_typed": replay(binaries, bad, reject=True)}


def proof_checks(binaries, project, config, logs):
    """Supplement Comparator with module replay, axiom inspection and direct replay."""
    module = config["solution_module"]
    names = config["theorem_names"]
    targets = ["MatchingSpec", "Solution"] + (["FullSolution"] if module == "FullSolution" else [])
    audit = project / "Inspect.lean"
    audit.write_text(f"module\nimport {module}\n" + "".join(f"#print axioms {n}\n" for n in names))

    def lake(*args, log=None):
        command = [binaries / "lake", *args]
        return run(isolate(binaries, command, [project], project), project, log=log)

    lake("build", *targets, log=logs / "build.log")
    modules = lake("env", "leanchecker", "-v", *targets, log=logs / "modules.log").decode()
    for target in targets:
        require(f"replaying {target}" in modules.splitlines(), f"Missing replay of {target}")
    output = lake("env", "lean", "-j1", "-M4000", "Inspect.lean", log=logs / "axioms.log").decode()
    axioms = {}
    for name in names:
        found = re.findall(rf"^'{re.escape(name)}' depends on axioms: \[(.*?)\]$", output, re.M)
        if f"'{name}' does not depend on any axioms" in output.splitlines():
            found.append("")
        require(len(found) == 1, f"No unambiguous axiom report for {name}")
        used = found[0].split(", ") if found[0] else []
        require(set(used) <= set(AXIOMS), f"Forbidden axioms for {name}: {used}")
        axioms[name] = used
    audit.unlink()
    export = logs / "solution.ndjson"
    export.write_bytes(lake("env", binaries / "leanexport", module, "--", "Quot", "Quot.mk",
                            "Quot.ind", "Quot.lift", *names))
    return {"axioms": axioms, "modules": targets, "export_sha256": sha(export.read_bytes()),
            "direct_kernel_exit_codes": replay(binaries, export)}
