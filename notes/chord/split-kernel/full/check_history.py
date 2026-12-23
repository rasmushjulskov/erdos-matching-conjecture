"""Verify the stored Linux transfer manifests against versioned sources and the job kit."""

import argparse
from hashlib import sha256
from pathlib import Path
import subprocess

from proof import canonical, digest, load, require
from routes import balanced, partition, point_tail, three_slots


ROOT = Path(__file__).resolve().parents[4]
HISTORY = Path(__file__).resolve().parent / "history"
SETS = (
    ("code", "06cbad47c84f0465b2d1c862b22433138bd59070", partition),
    ("balanced", "6323a5b070f159385f3725263a1c027b8053d735", balanced),
    ("full", "c701413cc18b19a20c44949f0de8bf7cba710ae5", three_slots),
    ("tail", "b14c4203627b7c856edab403faa13ebe432a7a79", point_tail),
)


def verify(base):
    plan = load(base / "input/plan.json.gz")
    kit = digest(base / "portable.zip")
    for label, rev, make in SETS:
        assignment = canonical(dict(role="linux", allocation=make(plan))) + b"\n"
        used = set()
        for line in (HISTORY / ("linux-" + label + ".sha256")).read_text().splitlines():
            pin, path = line.split()
            require(path not in used, "duplicate manifest entry")
            used.add(path)
            if path == "build/kernel-run/portable.zip":
                actual = kit
            elif path == "build/kernel-run/workers/linux/assignment.json":
                actual = sha256(assignment).hexdigest()
            elif label == "code" and path == "notes/chord/split-kernel/full/routes.py":
                actual = digest(HISTORY / "pilot/routes.py")
            else:
                require(path.startswith("notes/chord/split-kernel/"), "unknown source")
                data = subprocess.check_output(
                    ["git", "show", rev + ":" + path], cwd=ROOT
                )
                actual = sha256(data).hexdigest()
            require(pin == actual, "mismatch for " + label + " " + path)
        require(
            len(used) == {"code": 53, "balanced": 61, "full": 65, "tail": 69}[label],
            "incomplete manifest",
        )
        print(label, rev, len(used), "entries matched")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path)
    verify(parser.parse_args().base.resolve())
