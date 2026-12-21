"""Incremental, isolated development checks for the repository's Lean modules."""

import argparse
from concurrent.futures import FIRST_COMPLETED, CancelledError, ThreadPoolExecutor, wait
from contextlib import ExitStack, redirect_stdout
import fcntl
import hashlib
from itertools import islice
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import tempfile
from threading import Event
import time
import zipfile

ROOT = Path(__file__).resolve().parents[1]
WRAPPER = Path("scripts/lean.sh")
INDUCTION = Path("notes/chord/induction.sh")
TOOLCHAIN = Path("lean-toolchain")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
OUTPUTS = (".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig")
BATCH_SIZE = 8

# Lean 4.34.1's leanchecker scans the whole search path for every prefix.
# Call its own per-module operation on the exact names we already know.
# Import the checker from Lean's built-in path before adding project libraries.
REPLAY = r"""
import LeanChecker
open Lean
#eval show IO Unit from do
  let some libs ← IO.getEnv "REPLAY_PATH" | throw <| IO.userError "missing replay path"
  let some names ← IO.getEnv "REPLAY_MODULES" | throw <| IO.userError "missing replay list"
  initSearchPath (← getBuildDir) (System.SearchPath.parse libs)
  for name in names.splitOn "\n" do
    try
      replayFromImports name.toName
    catch e =>
      throw <| IO.userError s!"kernel replay failed for {name}: {e}"
    IO.println s!"replaying {name}"
"""


def digest(data):
    return hashlib.sha256(data).hexdigest()


def key(*parts):
    return digest(json.dumps(parts, sort_keys=True).encode())


def environment():
    """Fingerprint the compiler, checker, flags, hygiene rules and external libraries."""
    lean, checker = (os.environ[v] for v in ("LEAN_BIN", "CHECKER_BIN"))
    libdir = subprocess.check_output([lean, "--print-libdir"], text=True).strip()
    roots = dict.fromkeys([*os.environ["MATHLIB_PATHS"].split(os.pathsep), libdir])
    libraries = hashlib.sha256()
    for root in roots:
        # The pinned installations contain many GB. Track changes even if mtime is restored.
        if not os.path.isdir(root):
            continue  # Some optional package paths do not exist on a partial installation.
        for folder, dirs, files in os.walk(root, followlinks=True):
            dirs.sort()
            for name in sorted(files):
                if not name.endswith(OUTPUTS + (".dylib", ".so")):
                    continue
                path = os.path.join(folder, name)
                st = os.stat(path)
                libraries.update(
                    repr(
                        (
                            path,
                            st.st_dev,
                            st.st_ino,
                            st.st_size,
                            st.st_mtime_ns,
                            st.st_ctime_ns,
                        )
                    ).encode()
                )
    version = subprocess.check_output([lean, "--version"], text=True)
    prefix = Path(libdir).resolve().parent.parent
    # Respect external checkers and toolchain proxies. Only the pinned
    # companion binaries support the direct LeanChecker interface we use.
    compatible = (
        version.startswith("Lean (version 4.34.1,")
        and Path(lean).resolve() == prefix / "bin/lean"
        and Path(checker).resolve() == prefix / "bin/leanchecker"
        and Path(os.environ.get("LEAN_SYSROOT", prefix)).resolve() == prefix
        and (Path(libdir) / "LeanChecker.olean").is_file()
    )
    fingerprint = key(
        [(path, digest(Path(path).read_bytes())) for path in (lean, checker)],
        version,
        list(roots),
        libraries.hexdigest(),
        sys.version,
        {
            k: os.environ.get(k)
            for k in ("LEAN_SYSROOT", "LEAN_NUM_THREADS", "LEAN_MEM_MB")
        },
        digest(Path(__file__).read_bytes()),
    )
    return fingerprint, compatible


def snapshot(work):
    """Freeze local sources so concurrent edits cannot change what a cache key verifies."""
    hashes, modules = {}, {}
    for path in [WRAPPER, TOOLCHAIN, *sorted(Path("src").rglob("*.lean"))]:
        data = path.read_bytes()
        hashes[path] = digest(data)
        dest = work / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
        if path.suffix == ".lean":
            modules[".".join(path.relative_to("src").with_suffix("").parts)] = path
    (work / WRAPPER).chmod(0o700)
    return hashes, modules


def memory_arg():
    # The wrapper exports the selected limit. Standalone replay also supports an override.
    return "-M" + (
        os.environ.get("LEAN_MEM_MB")
        or ("12000" if sys.platform == "darwin" else "4000")
    )


def job_count(value):
    if value == "auto":
        try:
            ram_mb = os.sysconf("SC_PHYS_PAGES") * os.sysconf("SC_PAGE_SIZE") // 2**20
            worker_mb = int(memory_arg()[2:])
        except (OSError, ValueError):
            return 1
        if worker_mb <= 0:
            return 1
        return max(1, min(4, (os.cpu_count() or 1) // 2, ram_mb // (worker_mb + 1024)))
    if not value.isdecimal() or int(value) < 1:
        raise argparse.ArgumentTypeError("expected a positive integer or auto")
    return int(value)


def dependencies(work, modules, targets):
    """Use Lean's own batch header parser, including public, meta and import all."""
    raw = subprocess.check_output(
        [os.environ["LEAN_BIN"], "-j1", memory_arg(), "--deps-json", "--stdin"],
        input="".join(f"{p}\n" for p in modules.values()),
        text=True,
        cwd=work,
    )
    headers = dict(zip(modules, json.loads(raw)["imports"], strict=True))
    local = {name.split(".")[0] for name in modules}
    order, visiting = {}, set()

    def visit(name):
        if name in order:
            return
        if name in visiting:
            raise ValueError(f"Import cycle at {name}")
        if name not in headers:
            raise ValueError(f"No local Lean source for {name}")
        header = headers[name]
        if header["errors"]:
            raise ValueError(f"{name}: {header['errors']}")
        visiting.add(name)
        deps = []
        for imp in header["result"]["imports"]:
            dep = imp["module"]
            if dep.split(".")[0] in local:
                visit(dep)
                deps.append(dep)
        visiting.remove(name)
        order[name] = deps

    for target in targets:
        if target.endswith(".lean"):
            target = ".".join(Path(target).relative_to("src").with_suffix("").parts)
        visit(target)
    return order


def invoke(work, command, *, cancel=None, **kwargs):
    options = dict(
        cwd=work,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        **kwargs,
    )
    if cancel is None:
        return subprocess.run(command, **options)

    # Cancelling a Future cannot stop a running shell and its Lean child.
    # Give each parallel check its own process group and reap it on failure.
    with subprocess.Popen(command, start_new_session=True, **options) as proc:
        while not cancel.is_set():
            try:
                stdout, _ = proc.communicate(timeout=0.2)
                return subprocess.CompletedProcess(command, proc.returncode, stdout)
            except subprocess.TimeoutExpired:
                continue
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        raise CancelledError()


def checked_lines(run, *, echo=True):
    if echo or run.returncode:
        print(run.stdout, end="")
    run.check_returncode()
    return run.stdout.splitlines()


def check(work, name, source, cancel=None):
    run = invoke(work, [work / WRAPPER, "check", source], cancel=cancel)
    lines = checked_lines(run, echo=False)
    if f"BUILD PASS:   {source}" not in lines or not any(
        line.startswith("HYGIENE PASS: ") for line in lines
    ):
        print(run.stdout, end="")
        raise ValueError(f"Missing build or hygiene confirmation for {name}")
    i = 0
    while i < len(lines):
        line = lines[i]
        i += 1
        if m := re.fullmatch(r"'.*' depends on axioms: (.*)", line):
            body = m[1].strip()
            combined = line
            while body.startswith("[") and "]" not in body and i < len(lines):
                nxt = lines[i].strip()
                i += 1
                body = f"{body} {nxt}"
                combined = f"{combined} {nxt}"
            axioms = re.fullmatch(r"\[(.*)\]", body)
            if not axioms or {a.strip() for a in axioms[1].split(",") if a.strip()} - ALLOWED:
                print(run.stdout, end="")
                raise ValueError(f"Unexpected axiom: {combined}")
    return run.stdout


def memory_limit(run):
    """Lean can report a kernel exception or abort inside the interpreter."""
    if run.returncode == 1:
        return (
            "(kernel) excessive memory consumption detected" in run.stdout.splitlines()
        )
    return (
        run.returncode == -signal.SIGABRT
        and "lean::memory_exception" in run.stdout
        and "excessive memory consumption detected" in run.stdout
    )


def replay(work, names, batched):
    """Verify all names. Return whether the batch needed separate processes."""
    if batched:
        env = dict(os.environ)
        env.pop("LEAN_PATH", None)
        env["REPLAY_PATH"] = (
            str(work / "build/lib/lean") + os.pathsep + env["MATHLIB_PATHS"]
        )
        env["REPLAY_MODULES"] = "\n".join(names)
        run = invoke(
            work,
            [env["LEAN_BIN"], "-j1", memory_arg(), "-s131072", "--stdin"],
            env=env,
            input=REPLAY,
        )
        if len(names) > 1 and memory_limit(run):
            # A large kernel calculation can fit alone but exceed the budget
            # after earlier imports. Discard all confirmations from this process.
            print(
                f"Lean memory limit reached. Retrying {len(names)} modules and "
                "continuing with one process per module."
            )
            for module in names:
                replay(work, [module], batched=True)
            return True
    else:
        (name,) = names
        run = invoke(work, [work / WRAPPER, "replay", name])
    actual = [
        line.removeprefix("replaying ")
        for line in checked_lines(run)
        if line.startswith("replaying ")
    ]
    if not batched and actual != names:
        # The CLI interprets an umbrella module (e.g. EMC) as a prefix and
        # also reports its already built descendants, in filesystem order.
        lib = work / "build/lib/lean"
        subtree = lib.joinpath(*name.split("."))
        descendants = [
            ".".join(p.relative_to(lib).with_suffix("").parts)
            for p in subtree.rglob("*.olean")
        ]
        names = sorted([name, *descendants])
        actual.sort()
    if actual != names:
        raise ValueError(f"Kernel replay mismatch: expected {names}, got {actual}")
    return False


def seal(token, files):
    return key(token, {suffix: digest(data) for suffix, data in files.items()})


def restore(archive, token, output):
    """Verify all bytes and the input key before exposing anything on LEAN_PATH."""
    try:
        with zipfile.ZipFile(archive) as z:
            names = z.namelist()
            if (
                ".olean" not in names
                or not set(names) <= set(OUTPUTS)
                or len(set(names)) != len(names)
                or any(i.compress_type or i.flag_bits for i in z.infolist())
            ):
                return None
            files = {suffix: z.read(suffix) for suffix in names}
            result = seal(token, files)
            if result.encode() != z.comment:
                return None
    except (FileNotFoundError, zipfile.BadZipFile, EOFError, ValueError, RuntimeError):
        return None
    output.parent.mkdir(parents=True, exist_ok=True)
    for suffix, data in files.items():
        output.with_suffix(suffix).write_bytes(data)
    return result


def reuse_or_reserve(archive, token, output, locks, flush):
    """Keep the per-input lock until the batch passes. Never wait holding other locks."""
    if result := restore(archive, token, output):
        return result  # Publication is an atomic rename.
    archive.parent.mkdir(parents=True, exist_ok=True)
    with ExitStack() as attempt:
        lock = attempt.enter_context(archive.with_suffix(".lock").open("a"))
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            flush()
            fcntl.flock(lock, fcntl.LOCK_EX)
        # Another worktree may have finished between the first read and the lock.
        if result := restore(archive, token, output):
            return result
        locks.enter_context(attempt.pop_all())
    return None


def artifacts(output):
    files = {
        s: output.with_suffix(s).read_bytes()
        for s in OUTPUTS
        if output.with_suffix(s).is_file()
    }
    if ".olean" not in files:
        raise ValueError(f"Missing .olean for {output}")
    return files


def publish(archive, result, files):
    with tempfile.TemporaryDirectory(dir=archive.parent) as tmp:
        staged = Path(tmp) / "artifacts.zip"
        with zipfile.ZipFile(staged, "w") as z:
            for suffix, data in files.items():
                z.writestr(suffix, data)
            z.comment = result.encode()
        staged.replace(archive)


def verify(work, order, modules, hashes, *, context, cache, batched, verbose, jobs=1):
    results, pending, hits = {}, {}, 0
    rank = {name: i for i, name in enumerate(order)}
    waiting = dict.fromkeys(order)
    running, logs = {}, {}
    batch_size = BATCH_SIZE if batched else 1
    # Only the coordinator touches reservations, provisional seals and replay.
    # On error join active checks before releasing locks or deleting the snapshot.
    with ExitStack() as locks, ExitStack() as workers:
        pool = workers.enter_context(ThreadPoolExecutor(max_workers=jobs))
        cancel = Event() if jobs > 1 else None
        if cancel is not None:
            workers.callback(cancel.set)

        def build(name, output):
            log = check(work, name, modules[name], cancel)
            return log, artifacts(output)

        def report(name, log):
            if jobs == 1:
                print(log, end="")
            else:
                logs[name] = log

        def collect():
            done, _ = wait(running, return_when=FIRST_COMPLETED)
            for future in done:
                name, token, archive, output = running.pop(future)
                log, files = future.result()
                report(name, log)
                # Dependents can use a provisional result in this isolated build.
                results[name] = seal(token, files)
                pending[name] = (archive, output, files)

        def flush():
            nonlocal batch_size
            # Also called before a blocking flock. Workers never wait for locks.
            while running:
                collect()
            for name in sorted(logs, key=rank.get):
                print(logs[name], end="")
            logs.clear()
            if not pending:
                return
            names = sorted(pending, key=rank.get)
            start = 0
            while start < len(names):
                group = names[start : start + batch_size]
                if replay(work, group, batched):
                    # Keep replaying singly after a memory retry.
                    batch_size = 1
                start += len(group)
            for name in names:
                _, output, files = pending[name]
                if artifacts(output) != files:
                    raise ValueError(f"Artifacts changed during replay of {name}")
            for name in names:
                archive, _, files = pending[name]
                if archive is not None:
                    publish(archive, results[name], files)
            pending.clear()
            locks.close()

        while waiting:
            if len(running) == jobs or any(f.done() for f in running):
                collect()
                continue
            # Keep batch boundaries independent of worker completion order.
            # Count blocked imports against the window, but slide past hits.
            room = max(batch_size, jobs) - len(pending) - len(running)
            name = next(
                (
                    n
                    for n in islice(waiting, room)
                    if all(i in results for i in order[n])
                ),
                None,
            )
            if name is None:
                if running:
                    collect()
                else:
                    flush()
                continue
            del waiting[name]
            source = modules[name]
            output = work / "build/lib/lean" / source.relative_to("src")
            token = key(
                context, name, hashes[source], [results[i] for i in order[name]]
            )
            archive = None
            if cache is not None:
                archive = cache / token[:2] / (token + ".zip")
                if result := reuse_or_reserve(archive, token, output, locks, flush):
                    results[name] = result
                    hits += 1
                    if verbose:
                        report(name, f"REUSED {name}\n")
                    continue
            future = pool.submit(build, name, output)
            running[future] = (name, token, archive, output)
        flush()
    return hits


def options():
    parser = argparse.ArgumentParser(
        prog="./scripts/lean.sh incremental", description=__doc__
    )
    parser.add_argument(
        "targets",
        nargs="*",
        help="module names or src/*.lean paths (default: induction)",
    )
    parser.add_argument(
        "--fresh", action="store_true", help="skip all cache reads and writes"
    )
    parser.add_argument(
        "--jobs",
        type=job_count,
        default=os.environ.get("LEAN_JOBS", "1"),
        help="concurrent module checks (positive integer or auto, default: LEAN_JOBS or 1)",
    )
    parser.add_argument(
        "--replay",
        choices=("auto", "cli"),
        default="auto",
        help="use batched replay on the pinned toolchain (auto) or leanchecker per module (cli)",
    )
    parser.add_argument(
        "--verbose", action="store_true", help="show individual cache hits"
    )
    parser.add_argument(
        "--cache-dir", type=Path, help="override the private shared cache directory"
    )
    parser.add_argument(
        "--run", nargs=argparse.REMAINDER, help="run a command with the isolated build"
    )
    args = parser.parse_args()
    if args.run == []:
        parser.error("--run requires a command")
    for var in ("LEAN_BIN", "CHECKER_BIN", "MATHLIB_PATHS"):
        if not os.environ.get(var):
            parser.error("invoke through ./scripts/lean.sh incremental")
        # Both the wrapper and Lean's header reader will run inside the private copy.
        os.environ[var] = os.pathsep.join(
            os.path.abspath(path) for path in os.environ[var].split(os.pathsep)
        )
    return args


def main(args):
    start = time.monotonic()
    cache = (
        args.cache_dir
        or Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache")
        / "erdos-matching-conjecture/lean"
    )
    if not args.fresh:
        cache.mkdir(mode=0o700, parents=True, exist_ok=True)
        print(f"Cache: {cache}")
    (ROOT / "build").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="lean-", dir=ROOT / "build") as tmp:
        work = Path(tmp)
        hashes, modules = snapshot(work)
        targets = args.targets
        if not targets:
            hashes[INDUCTION] = digest(INDUCTION.read_bytes())
            targets = subprocess.check_output(
                [str(INDUCTION), "--list"], text=True
            ).splitlines()
            if not targets:
                raise ValueError("Empty induction target list")
        order = dependencies(work, modules, targets)
        print(f"Verifying {len(order)} modules in {work}")
        tools, compatible = environment()
        batched = compatible and args.replay == "auto"
        print(f"Kernel replay: {'batched' if batched else 'leanchecker CLI'}")
        context = key(tools, hashes[WRAPPER], hashes[TOOLCHAIN], batched)
        hits = verify(
            work,
            order,
            modules,
            hashes,
            context=context,
            cache=None if args.fresh else cache,
            batched=batched,
            verbose=args.verbose,
            jobs=args.jobs,
        )

        inputs = [WRAPPER, TOOLCHAIN, *(modules[n] for n in order)]
        if not args.targets:
            inputs.append(INDUCTION)

        def confirm_inputs():
            if environment() != (tools, compatible):
                raise ValueError(
                    "Lean toolchain or external libraries changed during verification. Rerun."
                )
            for path in inputs:
                if digest(path.read_bytes()) != hashes[path]:
                    raise ValueError(f"{path} changed during verification. Rerun.")

        confirm_inputs()
        if args.run:
            lib = str(work / "build/lib/lean")
            env = dict(
                os.environ,
                LEAN_BUILD_DIR=lib,
                LEAN_PATH=lib + os.pathsep + os.environ["MATHLIB_PATHS"],
            )
            subprocess.run(args.run, check=True, env=env)
            confirm_inputs()
        elapsed = time.monotonic() - start
        print(
            f"PASS {len(order)} modules, {len(order) - hits} built and replayed, {hits} reused, {elapsed:.2f}s"
        )


def _terminate(signum, _frame):
    raise SystemExit(128 + signum)


if __name__ == "__main__":
    for sig in (signal.SIGTERM, signal.SIGHUP):
        signal.signal(sig, _terminate)
    try:
        args = options()
        # Preserve the stdout of a dependent audit, e.g. rows.sh, byte for byte.
        with redirect_stdout(sys.stderr if args.run else sys.stdout):
            main(args)
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        sys.exit(f"FAIL {error}")
