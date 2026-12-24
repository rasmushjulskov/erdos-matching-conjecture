#!/usr/bin/env python3
"""Compile the modules of one job from source and replay each one in the Lean kernel.

  check.py JOB --mathlib DIR --archives DIR --objects DIR --out DIR

`--objects` holds the results of earlier jobs. Their objects are used only if the
receipt was made for the same plan, the same Lean and the same Mathlib, and every
byte matches it. `finish.py` compares all receipts with each other again.
"""
from __future__ import annotations

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import signal
import subprocess
import tempfile
import threading
import time

from common import META, ROOT, SUFFIXES, closure, filehash, load, require, source_path
import sources

# SHA-256 over the sorted lines "digest  path" of all compiled files in lib/lean of Lean 4.34.1.
LEAN_OBJECTS = "c2c979dd551b5c2d1c1374936ac16180aff00508869dd82d42c75b572acfa0b3"
SORRY = re.compile(r"declaration uses ['`]?sorry['`]?|\bsorryAx\b")


def tools(mathlib):
    """The same pinned toolchain and Mathlib checks as the core audit."""
    core = runpy.run_path(str(ROOT / "ci/verify-lean-core.py"))
    meta = json.loads((ROOT / "meta/lean-closure.json").read_bytes())
    env, lean, checker, version, rev = core["prepare_environment"](meta, mathlib.resolve())
    check_toolchain(Path(lean).resolve().parents[1] / "lib/lean")
    return env, lean, checker, dict(lean=release(version), mathlib=rev, objects=filehash(META / "mathlib-objects.tsv"))


def release(version):
    """`lean --version` without the platform: jobs of one plan may run on Linux and on macOS."""
    found = re.fullmatch(r"Lean \((version \S+), [\w.-]+, (commit [0-9a-f]{40}), Release\)", version)
    require(found is not None, f"unexpected Lean version: {version}")
    return ", ".join(found.groups())


def hardlink(source, target):
    """The same file under a second name; a copy if the folders are on different disks."""
    target.parent.mkdir(parents=True, exist_ok=True)
    require(not target.exists(), f"two files for {target.name}")
    try:
        os.link(source, target)
    except OSError:
        shutil.copyfile(source, target)


def compiled(root):
    return sorted(p for p in root.rglob("*") if p.is_file() and p.name.endswith((*SUFFIXES, ".ir.sig")))


def check_toolchain(folder):
    """Lean's own compiled library, the same files on Linux and on macOS."""
    rows = "".join(f"{filehash(p)}  lean/{p.relative_to(folder).as_posix()}\n" for p in compiled(folder))
    found = sha256("".join(sorted(rows.splitlines(True), key=lambda r: r[66:])).encode()).hexdigest()
    require(found == LEAN_OBJECTS, "the compiled library of Lean is not the pinned one")


def merge(paths, folder, toolchain, table):
    """One import folder for Mathlib and its packages, with every compiled file compared with its pinned SHA-256.
    Files that are not pinned are left out, so that no import can find them. One folder also saves time: for each
    object leanchecker tries every import folder in turn. Lean finds its own library itself."""
    pins = dict(row.split("\t") for row in table.read_text().splitlines())
    for root in map(Path, paths.split(os.pathsep)):
        if root.resolve() == toolchain.resolve():
            continue
        require(root.parts[-4:] == (".lake", "build", "lib", "lean"), f"unexpected library folder {root}")
        package = root.parts[-5] if root.parts[-6:-5] == ("packages",) else "mathlib"
        for p in compiled(root):
            name = p.relative_to(root)
            pin = pins.get(f"{package}/{name.as_posix()}")
            if pin:
                require(filehash(p) == pin, f"changed library object {name}")
                hardlink(p.resolve(), folder / name)
    return folder


def objects(folder, module):
    base = folder / source_path(module)
    return {s: base.with_suffix(s) for s in SUFFIXES if base.with_suffix(s).is_file()}


def read_receipts(folder, plan_hash):
    """Results of earlier jobs by job name."""
    found = {}
    for path in sorted(Path(folder).glob("*/receipt.json")) if folder else []:
        r = json.loads(path.read_text())
        require(r["status"] == "PASS" and r["plan"] == plan_hash, f"{path} is not a result for this plan")
        require(r["job"] not in found, f"two results for {r['job']}")
        found[r["job"]] = (r, path.parent / "lib")
    return found


def link(receipts, names, plan, lib, identity):
    """Put the verified objects of earlier jobs into the import folder."""
    digests = {}
    for m in plan.modules:
        if m.name not in names:
            continue
        require(m.job in receipts, f"no result of {m.job}, needed for {m.name}")
        r, root = receipts[m.job]
        require(r["tools"] == identity, f"{m.job} used another Lean or Mathlib")
        want = r["modules"][m.name]["objects"]
        have = objects(root, m.name)
        require(set(have) == set(want) and ".olean" in want, f"missing or extra objects of {m.name}")
        for suffix, path in have.items():
            require(filehash(path) == want[suffix], f"changed object of {m.name}")
            hardlink(path.resolve(), (lib / source_path(m.name)).with_suffix(suffix))
        digests[m.name] = want
    return digests


def headers(lean, env, src, modules):
    """Lean's own header parser must agree with the listed imports."""
    paths = [str(src / source_path(m.name)) for m in modules]
    raw = subprocess.run([lean, "-j1", "--deps-json", "--stdin"], input="".join(p + "\n" for p in paths),
                         text=True, capture_output=True, check=True, env=env).stdout
    for m, row in zip(modules, json.loads(raw)["imports"], strict=True):
        require(not row["errors"], f"header of {m.name}: {row['errors']}")
        names = [i["module"] for i in row["result"]["imports"]]
        local = dict.fromkeys(n for n in names if n.split(".")[0] in ("EMC", "Erdos1020General"))
        require(set(local) == set(m.deps), f"{m.name} imports other modules than listed")


class Runner:
    def __init__(self, env, lean, checker, src, lib):
        self.env, self.lean, self.checker, self.src, self.lib = env, lean, checker, src, lib
        self.stop, self.live, self.lock = threading.Event(), set(), threading.Lock()

    def run(self, command):
        require(not self.stop.is_set(), "stopped after another failure")
        with tempfile.TemporaryFile("w+") as out:
            start = time.monotonic()
            p = subprocess.Popen(command, stdout=out, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL,
                                 env=self.env, start_new_session=True)
            with self.lock:
                self.live.add(p)
            _, status, usage = os.wait4(p.pid, 0)
            p.returncode = os.waitstatus_to_exitcode(status)
            with self.lock:
                self.live.discard(p)
            out.seek(0)
            peak = usage.ru_maxrss // (1024 * 1024 if os.uname().sysname == "Darwin" else 1024)
            return p.returncode, out.read(), round(time.monotonic() - start, 1), peak

    def kill(self):
        self.stop.set()
        with self.lock:
            for p in self.live:
                try:
                    os.killpg(p.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass

    def module(self, m, limit):
        """Returns None on failure together with the output, so that the caller can repeat with more memory."""
        target = (self.lib / source_path(m.name)).with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        for p in objects(self.lib, m.name).values():
            p.unlink()
        code, text, build, peak = self.run([self.lean, "-j1", f"-M{limit}", "-s131072", "-R", self.src, "-o", target,
                                            self.src / source_path(m.name)])
        if code:
            return None, text
        if SORRY.search(text):
            raise ValueError(f"{m.name} uses sorry\n{text[-2000:]}")
        code, text, replay, top = self.run([self.checker, "-v", m.name])
        if code or f"replaying {m.name}" not in text.splitlines():
            return None, text
        return dict(source=m.sha256, objects={s: filehash(p) for s, p in objects(self.lib, m.name).items()},
                    build_s=build, replay_s=replay, peak_mb=max(peak, top)), text


def read_peaks(path):
    """Memory of each module in MB in an earlier run. It only sets the order of the work, so it is not pinned."""
    rows = [row.split("\t") for row in path.read_text().splitlines()] if path.is_file() else []
    return {name: int(peak) for name, peak in rows}


def build(runner, modules, workers, limit, alone, deadline, peaks=None, room=float("inf")):
    """Run every module after its imports. A failure is repeated once, alone, with the larger limit.
    Modules run together only while their expected peaks fit in `room`. One that is expected to need more than
    `limit` waits for a turn alone."""
    peaks = peaks or {}
    own = {m.name: m for m in modules}
    waiting = {m.name: {d for d in m.deps if d in own} for m in modules}
    done, retry, running = {}, [], {}
    with ThreadPoolExecutor(workers) as pool:
        try:
            while len(done) < len(modules):
                require(time.monotonic() < deadline, "the time limit of this job is used up")
                for n in [n for n, w in waiting.items() if not w and peaks.get(n, 0) > limit]:
                    del waiting[n]
                    retry.append(n)
                ready = [n for n, w in waiting.items() if not w]
                if not running and not ready and retry:
                    name = retry.pop(0)
                    result, text = runner.module(own[name], alone)
                    require(result is not None, f"{name} failed\n{text[-4000:]}")
                    result["alone"] = True
                    finished = [(name, result)]
                else:
                    for n in ready:
                        used = sum(peaks.get(x, 0) for x in running.values())
                        if len(running) == workers or running and used + peaks.get(n, 0) > room:
                            break
                        del waiting[n]
                        running[pool.submit(runner.module, own[n], limit)] = n
                    require(running, "no module can run")
                    ended, _ = wait(running, timeout=60, return_when=FIRST_COMPLETED)
                    finished = []
                    for f in ended:
                        name = running.pop(f)
                        result, text = f.result()
                        if result is None:
                            print(f"REPEAT {name} alone: {text.strip()[-200:]!r}", flush=True)
                            retry.append(name)
                        else:
                            finished.append((name, result))
                for name, result in finished:
                    done[name] = result
                    for w in waiting.values():
                        w.discard(name)
                    print(f"PASS {len(done)}/{len(modules)} {name} build {result['build_s']} s, "
                          f"replay {result['replay_s']} s, {result['peak_mb']} MB", flush=True)
        except BaseException:
            runner.kill()
            raise
    return done


def main():
    cli = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    cli.add_argument("job")
    cli.add_argument("--mathlib", type=Path, required=True)
    cli.add_argument("--archives", type=Path, required=True)
    cli.add_argument("--objects", type=Path)
    cli.add_argument("--out", type=Path, required=True)
    cli.add_argument("--meta", type=Path, default=META)
    cli.add_argument("--root", type=Path, default=ROOT, help="folder with src/ and proof/src/")
    cli.add_argument("--workers", type=int, default=4)
    cli.add_argument("--memory-mb", type=int, default=6000)
    cli.add_argument("--alone-mb", type=int, default=24000, help="also counts the mapped object files")
    cli.add_argument("--room-mb", type=int, default=13000, help="for modules that run together, by meta/full/peaks.tsv")
    cli.add_argument("--minutes", type=int, default=330)
    args = cli.parse_args()
    deadline = time.monotonic() + 60 * args.minutes
    plan, plan_hash = load(args.meta), filehash(args.meta / "plan.json")
    require(plan.of(args.job), f"unknown job {args.job}")
    args.out.mkdir(parents=True)        # never mix two results
    env, lean, checker, identity = tools(args.mathlib)
    lib = args.out / "lib"
    with tempfile.TemporaryDirectory(dir=args.out) as tmp:
        src, path = Path(tmp) / "src", Path(tmp) / "lib"
        path.mkdir()
        modules = sources.collect(plan, args.job, args.archives, src, args.root)
        names = {m.name for m in modules}
        used = link(read_receipts(args.objects, plan_hash), closure(plan.modules, names) - names, plan, path, identity)
        libraries = merge(env["MATHLIB_PATHS"], Path(tmp) / "mathlib", Path(lean).resolve().parents[1] / "lib/lean",
                          META / "mathlib-objects.tsv")
        env["LEAN_PATH"] = os.pathsep.join([str(path.resolve()), str(libraries.resolve())])
        headers(lean, env, src, modules)
        print(f"START {args.job}: {len(modules)} modules from source over {len(used)} earlier ones", flush=True)
        done = build(Runner(env, lean, checker, src.resolve(), path.resolve()), modules, args.workers, args.memory_mb,
                     args.alone_mb, deadline, read_peaks(args.meta / "peaks.tsv"), args.room_mb)
        for name in names:
            for suffix, p in objects(path, name).items():
                target = (lib / source_path(name)).with_suffix(suffix)
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.move(p, target)
    receipt = dict(status="PASS", job=args.job, plan=plan_hash, tools=identity, platform=f"{os.uname().sysname} {os.uname().machine}",
                   programs={p.name: filehash(p) for p in (Path(lean), Path(checker), Path(__file__))},
                   modules=done, used=used)
    (args.out / "receipt.json").write_text(json.dumps(receipt, sort_keys=True) + "\n")
    print(f"PASS {args.job}: {len(done)} modules compiled from source and replayed in the kernel")


if __name__ == "__main__":
    main()
