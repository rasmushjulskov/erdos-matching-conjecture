"""One foreground Linux checker. A transient user service owns this process.

No networking, no writes outside the worker directory, no access to the
independent build. A change to the host's OOM-kill count stops the child.
"""

import argparse
import fcntl
import os
from pathlib import Path
import resource
import signal
import subprocess
import sys
import time

from audit import sealed
from peer import local_stamp
from plan import PLAN
from proof import digest, key, load, require, store
from routes import REMOTE, validate
from groups import assignments
from balance import linux_safe

HERE = Path(__file__).resolve().parent


def read_metric(path, name):
    lines = Path(path).read_text().splitlines()
    for line in lines:
        fields = line.split()
        if fields[0] == name:
            return int(fields[1])
    raise RuntimeError(f"missing {name} in {path}")


def oom_count():
    return read_metric("/proc/vmstat", "oom_kill")


def budget():
    require(
        sys.platform == "linux" and os.getpriority(os.PRIO_PROCESS, 0) == 15, "expected nice 15"
    )
    require(int(Path("/proc/self/oom_score_adj").read_text()) >= 900, "OOM priority")
    group = Path("/sys/fs/cgroup") / Path("/proc/self/cgroup").read_text().strip().split("::")[
        1
    ].lstrip("/")
    require(int((group / "memory.max").read_text()) == 4500 * 1024**2, "wrong cgroup memory bound")
    quota, period = map(int, (group / "cpu.max").read_text().split())
    require(quota <= period, "one core at most")
    require(0 < int(os.environ["SPLIT_MAX_MB"]) <= 4000, "required process memory ceiling")
    resource.setrlimit(resource.RLIMIT_AS, (3900000 * 1024, 3900000 * 1024))
    print(
        "limited",
        group.name,
        os.getpriority(os.PRIO_PROCESS, 0),
        "OOM count",
        oom_count(),
        flush=True,
    )


def safe(baseline, worker, tag):
    current = oom_count()
    if current != baseline:
        store(
            worker / "oom-stop.json", dict(start=baseline, now=current, page=tag, time=time.time())
        )
        raise RuntimeError(f"OOM kill detected at {tag}, stopping NanoDa")


def run_page(args, worker, tag, file, pin, start, limit):
    cmd = [
        sys.executable,
        "-B",
        "-S",
        "-u",
        HERE / "offline.py",
        "check",
        worker,
        file,
        "--only",
        tag,
        "--kit",
        args.root / "portable.zip",
        "--pin",
        pin,
        "--kit-pin",
        args.kit_pin,
        "--platform",
        args.platform,
    ]
    log = worker / "logs" / (tag + ".log")
    with log.open("ab") as out:
        child = subprocess.Popen(cmd, start_new_session=True, stdout=out, stderr=subprocess.STDOUT)
        try:
            while child.poll() is None:
                safe(start, worker, tag)
                if read_metric("/proc/meminfo", "MemAvailable:") < limit:
                    raise RuntimeError(f"low available RAM at {tag}, stopping before OOM")
                try:
                    child.wait(timeout=0.5)
                except subprocess.TimeoutExpired:
                    continue
        except BaseException:
            if child.poll() is None:
                os.killpg(child.pid, signal.SIGKILL)
                child.wait()
            raise
        safe(start, worker, tag)
        if child.returncode:
            raise RuntimeError(
                f"worker failure {tag}: {log.read_bytes()[-1100:].decode(errors='replace')}"
            )


def serve(args, worker):
    budget()
    start = oom_count()
    require(not (worker / "oom-stop.json").exists(), "review OOM stop before resuming")
    require(digest(args.root / "portable.zip") == args.kit_pin, "wrong portable kit")
    require(key(local_stamp(worker / "input")) == args.platform, "platform pin")
    require(
        digest(Path(os.environ["CARGO_TARGET_DIR"]) / "release/project") == args.project_pin,
        "projector pin",
    )
    plan = load(worker / "input/plan.json.gz")
    value = validate(plan, load(worker / "assignment.json")["allocation"])
    require(
        load(worker / "assignment.json") == dict(role="linux", allocation=value),
        "different worker assignment",
    )
    pages = {p["tag"]: p for p in plan["pages"]}
    require(sealed(worker / "proof" / REMOTE, pages[REMOTE], PLAN), "Linux pilot incomplete")
    (worker / "logs").mkdir(exist_ok=True)
    ready = worker / "ready"
    ready.mkdir(exist_ok=True)
    for tag in value["linux"]:
        if tag == REMOTE:
            continue
        spec = pages[tag]
        require(
            linux_safe(spec, assignments()[tag][0]),
            "page outside Linux budget",
        )
        mark = ready / (tag + ".json")
        result = worker / (tag + ".zip")
        target = worker / "proof" / tag
        if mark.exists():
            rec = load(mark)
            require(
                rec["tag"] == tag
                and rec["sha"] == digest(result)
                and sealed(target, spec, PLAN)
                and rec["seal"] == key(load(target / "sealed.json")),
                "changed completed page",
            )
            continue
        file = args.root / "transfers" / (tag + ".in")
        note = file.with_suffix(".json")
        print("awaiting", tag, time.strftime("%FT%TZ", time.gmtime()), flush=True)
        while True:
            safe(start, worker, tag)
            if (worker / "stop-after-page").exists():
                print("yielded at", tag, flush=True)
                return
            if (
                file.exists()
                and note.exists()
                and read_metric("/proc/meminfo", "MemAvailable:") > 2700000
            ):
                break
            time.sleep(2)
        supplied = load(note)
        require(supplied["tag"] == tag and supplied["sha"] == digest(file), "wrong input packet")
        stamp = time.time_ns()
        print("checking", tag, stamp, flush=True)
        if not result.exists():
            run_page(args, worker, tag, file, supplied["sha"], start, 1250000)
        safe(start, worker, tag)
        require(sealed(target, spec, PLAN), "no final local seal")
        actual = load(target / "input.json.gz")
        del actual["scan"]
        require(supplied["source"] == actual, "mismatched exporter input")
        seal = load(target / "sealed.json")
        require(seal["peak_mb"] <= 4000, "over-budget result")
        record = dict(
            tag=tag,
            start=stamp,
            stop=time.time_ns(),
            sha=digest(result),
            seal=key(seal),
            platform=args.platform,
            owners=seal["owners"],
            cpu=seal["cpu_s"],
            peak=seal["peak_mb"],
            pieces=seal["pieces"],
        )
        store(mark, record)
        print("ready", record, flush=True)
    print("all delegated points ready", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    for arg in ["platform", "kit-pin", "project-pin"]:
        parser.add_argument("--" + arg, required=True)
    args = parser.parse_args()
    args.root = args.root.resolve()
    worker = args.root / "workers/linux"
    with (worker / "service.lock").open("a+") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        serve(args, worker)


if __name__ == "__main__":
    main()
