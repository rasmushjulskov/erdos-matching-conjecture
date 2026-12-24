"""One fixed job, one shared slot at a time. Stop on failure or lack of space.

Use the same command after an interruption. Only sealed pages are considered
complete. The composition step itself reopens every individual receipt.
"""

import argparse
import fcntl
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import time

from budget import FLOOR, MARGIN, Resources
from proof import load, key, store, require
from plan import PLAN
from routes import permitted

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
LOCAL = HERE.parent / "local.sh"
DEFAULT = Path.home() / ".cache/erdos-1020-general/budget/turn.py"


def check_free(base):
    free = shutil.disk_usage(base).free
    if free < FLOOR + MARGIN:
        raise Resources(f"insufficient free disk {free}")


def run_command(args, number, step, cmd):
    base = args.base
    start = time.monotonic()
    keyname = f"{number:05d}-{step}"
    path = base / "logs" / f"{keyname}.log"
    check_free(base)
    print("request", step, number, time.strftime("%FT%TZ", time.gmtime()), path, flush=True)
    label = "idle-split-" + step
    if base.parent.name == "workers":
        label += "-" + base.name
    argv = [
        sys.executable,
        "-B",
        "-S",
        args.turn,
        label,
        "--",
        "bash",
        LOCAL,
        sys.executable,
        "-B",
        "-S",
        "-u",
        *cmd,
    ]
    env = dict(os.environ, PYTHONNOUSERSITE="1")
    with path.open("x") as out:
        proc = subprocess.Popen(
            argv, cwd=REPO, stdout=out, stderr=subprocess.STDOUT, env=env, start_new_session=True
        )
        try:
            with path.open() as follow:
                while True:
                    line = follow.readline()
                    if line:
                        if line.startswith(
                            (
                                "turn:",
                                "SEALED ",
                                "RESOURCE",
                                "OVERSIZE",
                                "REJECTED",
                                "turn metrics",
                                "turn boundary",
                                "exporting ",
                                "Traceback",
                            )
                        ):
                            print(line.rstrip()[:420], flush=True)
                        continue
                    if proc.poll() is not None:
                        break
                    try:
                        proc.wait(timeout=1)
                    except subprocess.TimeoutExpired:
                        pass
        except BaseException:
            if proc.poll() is None:
                os.killpg(proc.pid, signal.SIGTERM)
                proc.wait()
            raise
    print(
        "yield",
        step,
        number,
        "status",
        proc.returncode,
        "wait+run",
        round(time.monotonic() - start, 1),
        flush=True,
    )
    if proc.returncode:
        print(path.read_bytes()[-2200:].decode(errors="replace"), file=sys.stderr)
        raise SystemExit(proc.returncode if proc.returncode > 0 else 128 - proc.returncode)


def progress(base, plan):
    done = set()
    n = 0
    seals = {}
    for spec in plan["pages"]:
        tag = spec["tag"]
        folder = base / "proof" / tag
        path = folder / "sealed.json"
        if path.exists():
            seal = load(path)
            require(seal["page"] == tag and seal["plan"] == PLAN, "wrong page or plan")
            n += seal["pieces"]
            done.add(tag)
            seals[tag] = key(seal)
        elif (folder / "current.json").exists():
            n += len(load(folder / "current.json"))
    return done, n, seals


def drive(args):
    base = args.base
    plan = load(base / "input/plan.json.gz")
    require(key(plan) == PLAN, "unknown job")
    dest = base / "logs"
    dest.mkdir(exist_ok=True)
    number = 1 + max([int(p.name[:5]) for p in dest.glob("[0-9][0-9][0-9][0-9][0-9]-*.log")] + [1])
    pages = {p["tag"] for p in plan["pages"]}
    selected = permitted(base, plan, args.only)
    require(selected <= pages and set(args.first) <= pages, "unknown pages")
    if not args.admit_final:
        selected = selected - {"closing", "theorem"}
    require(selected, "empty job")
    done, count, seal = progress(base, plan)
    for i in range(args.turns or 10000):
        if (base / "pause-after-turn").exists():
            print("pause requested, all finished pieces retained", flush=True)
            return
        if not (selected - done):
            print(
                "all requested pages sealed",
                len(done),
                "of",
                len(pages),
                count,
                "receipts",
                flush=True,
            )
            if pages == done and args.admit_final:
                run_command(args, number, "compose", [HERE / "compose.py", base])
            elif not args.only:
                print("holding the two final pages for the clean build", flush=True)
            return
        cmd = [HERE / "run.py", base, "--seconds", str(args.seconds)]
        if args.admit_final:
            cmd += ["--admit-final"]
        if args.only:
            cmd += ["--only", *args.only]
        if args.first:
            cmd += ["--first", *args.first]
        run_command(args, number, "proof", cmd)
        after, n, post = progress(base, plan)
        require(done <= after and all(post[p] == s for p, s in seal.items()), "changed sealed page")
        require(
            n > count or len(after) > len(done),
            "no progress. Check the last turn before restarting",
        )
        store(
            dest / f"{number:05d}-checkpoint.json",
            dict(
                plan=PLAN,
                pages=len(after),
                seals=key(post),
                receipts=n,
                free=shutil.disk_usage(base).free,
            ),
        )
        print(len(after), "sealed", len(selected - after), "queued", n, "receipts", flush=True)
        number += 1
        done, count, seal = after, n, post


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path)
    parser.add_argument("--turn", type=Path, default=DEFAULT)
    parser.add_argument("--turns", type=int)
    parser.add_argument("--seconds", type=int, default=540)
    parser.add_argument("--only", nargs="*", default=[])
    parser.add_argument("--first", nargs="*", default=[])
    parser.add_argument("--admit-final", action="store_true")
    args = parser.parse_args()
    args.base = args.base.resolve()
    args.turn = args.turn.resolve()
    require(
        args.turn.is_file()
        and (args.turns is None or args.turns > 0)
        and 120 <= args.seconds <= 555,
        "invalid turn budget or missing queue",
    )
    with (args.base / "supervisor.lock").open("a+") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        drive(args)


if __name__ == "__main__":
    try:
        main()
    except Resources as e:
        print("RESOURCE STOP", e, flush=True)
        raise SystemExit(75)
