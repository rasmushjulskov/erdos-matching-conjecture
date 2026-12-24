"""One bounded turn. Receipts outlive exports. Fully closed means compose.py passed."""

import argparse
import fcntl
from pathlib import Path
import shutil
import sys
import time

from budget import Turn, Resources, Oversize
import verify
from prepare import require, digest, check_inputs
from proof import INDEX, PINS, key, store, load, prove, tools, official
from plan import PLAN, SCOPE, RAW_POLY, LAST, ordered, MOD, SIGN
from groups import project, selection, targets
from audit import breakdown, inspect, sealed
from writer import emit
from compose import verify_sources
from routes import BALANCED, THREE_SLOTS, POINT_TAIL, permitted

RISK = [
    "PocketAt33",
    "MidCells00_00",
    "LowLineY3Table",
    "LowLineRows",
    "MidCells15_00",
    "LS3CertA",
    "LowLineY4Table",
]


def peak(record):
    return max(record["nanoda"]["rss_mb"], record["nanoda"]["footprint_mb"])


def prioritize(pending, rows, priority):
    def rank(spec):
        group = spec["kind"]
        names = {rows[i][0] for i in spec["ids"]}
        risk = min((i for i, p in enumerate(RISK) if MOD + p in names), default=100)
        if spec["tag"] in priority:
            return (-10, priority.index(spec["tag"]))
        if group == "poly":
            return (0, 0)
        if risk < 100:
            return (1, risk)
        if group in ("core", "library", "application"):
            return (2, 0)
        if group == "legacy":
            return (3, 0)
        if group == "leaf":
            return (4, 0)
        if group == "joins":
            return (5, 0)
        return (6, 0)

    return sorted(pending, key=rank)


def reset(path):
    if path.exists():
        require(path.is_dir() and not path.is_symlink(), "not a scratch directory")
        shutil.rmtree(path)
    path.mkdir(parents=True)


def allowance(kind, seconds):
    """Reserve time to finish one group, including on the short test turns."""
    # A table group took 288 seconds and a legacy point took 218 seconds.
    # Finish a running proof unconditionally. Yield before starting a new one.
    if kind in {"application", "legacy"}:
        return min(240, max(22, seconds - 60))
    return 74 if kind in {"core", "library"} else 22


def stagger(root, queue, plan):
    """Keep the remaining large layouts apart. Other queues can check points."""
    heavy = (
        ("two", "application-008"),
        ("one", "application-005"),
        ("original", "application-003"),
        ("one", "application-009"),
    )
    remaining = []
    for who, tag in heavy:
        worker = root if who == "original" else root / "workers" / who
        if not (worker / "proof" / tag / "sealed.json").is_file():
            remaining.append(tag)
    delayed = set(remaining[1:]).intersection(queue)
    if not delayed:
        return queue
    ready = [t for t in queue if t not in delayed]
    if remaining[0] in queue:
        return ready
    points = {
        s["tag"]
        for s in plan["pages"]
        if s["kind"] == "leaf" and all(SIGN.fullmatch(m)[1] == "Word" for m in s["signs"])
    }
    return sorted(ready, key=lambda t: t not in points)


class Work:
    def __init__(self, base, turn):
        self.base = base
        self.turn = turn
        self.work = base / "input"
        self.temp = base / "active"
        self.temp.mkdir(exist_ok=True)
        self.index = load(self.work / "index.json")
        require(digest(self.work / "index.json") == INDEX, "input view changed")
        self.plan = load(self.work / "plan.json.gz")
        self.pinkey = key(self.plan)
        require(
            self.pinkey == PLAN and digest(self.work / "scope") == SCOPE, "plan or scope mismatch"
        )
        self.rows, _ = ordered(self.work)
        self.fixed = verify.read_instances(self.work / "instances.json", PINS["instances"])
        self.binaries = tools()
        self.standard = official(self.work / "standard.ndjson", self.temp)
        self.binary = load(self.work / "binary.json")
        self.cuttable = {n for m, n in self.rows if n not in self.fixed}
        self.byname = {n: i for i, (m, n) in enumerate(self.rows)}
        self.sigs = [self.binaries]
        self.shared = self.work
        self.queue = []
        self.stagger = False
        route = self.base / "assignment.json"
        if route.exists():
            record = load(route)
            if key(record["allocation"]) in (BALANCED, THREE_SLOTS, POINT_TAIL):
                self.queue = record["allocation"][record["role"]]
                self.stagger = (
                    key(record["allocation"]) in (THREE_SLOTS, POINT_TAIL)
                    and record["role"] != "linux"
                )
                if record["role"] in ("one", "two") and self.base.parent.name == "workers":
                    # Local workers have partial module symlink sets from the first allocation.
                    # Share only the read-only, pinned export inputs, never the active directory.
                    home = self.base.parent.parent / "input"
                    require(
                        digest(home / "index.json") == INDEX
                        and digest(home / "scope") == SCOPE
                        and key(load(home / "plan.json.gz")) == PLAN
                        and digest(home / "emit") == self.binary["emit"],
                        "different local inputs",
                    )
                    self.shared = home
        print("plan", self.pinkey, "time", time.strftime("%FT%TZ", time.gmtime()), flush=True)

    def inputs(self, spec):
        if spec["kind"] != "final":
            return self.shared, self.index
        from bind import final_view

        return final_view(self.base, self.index, spec)

    def generate(self, spec, temp):
        work, index = self.inputs(spec)
        raw = temp / "raw.ndjson"
        meta = temp / "export.json"
        binary = self.binary
        require(
            digest(work / "emit") == binary["emit"] and binary["test"]["sha"] == PINS["extremes"],
            "unverified export driver",
        )
        if meta.exists() and raw.is_file():
            descriptor = load(meta)
            if (
                descriptor["sha"] == digest(raw)
                and descriptor["plan"] == self.pinkey
                and descriptor["spec"] == key(spec)
                and descriptor["binary"] == self.binary["emit"]
                and descriptor["modules"] == key({m: index[m]["files"] for m in descriptor["used"]})
            ):
                return descriptor
        self.turn.guard(full=True, reserve=350_000_000)
        if meta.exists():
            meta.unlink()
        self.turn.guard()
        wanted = {self.rows[j][1] for j in spec["ids"]}
        cuts = self.cuttable - wanted
        ts = targets(spec, self.rows)
        print("exporting", spec["tag"], len(ts), "roots", flush=True)
        stats = emit(work, temp, self.turn, spec["modules"], spec.get("overlay", []), cuts, ts)
        require("panic" not in (temp / "export.log").read_text().lower(), "Lean export panic")
        used = check_inputs(work, temp / "export.log", index)
        required = set(spec["modules"]) | set(spec.get("overlay", []))
        require(
            required <= set(used) and set(spec.get("signs", [])) <= set(used),
            "missing export inputs",
        )
        if spec["kind"] != "final":
            require(not set(LAST).intersection(used), "premature final objects")
        sig = digest(raw)
        print("export", spec["tag"], raw.stat().st_size, sig, stats, flush=True)
        if spec["tag"] == "poly":
            require(sig == RAW_POLY, "polynomial writer mismatch")
        if spec["kind"] == "leaf":
            for m in spec["signs"]:
                require(SIGN.fullmatch(m), "unexpected sign source")
        info = dict(
            sha=sig,
            used=used,
            modules=key({m: index[m]["files"] for m in used}),
            plan=self.pinkey,
            spec=key(spec),
            binary=binary["emit"],
            cost=stats,
            bytes=raw.stat().st_size,
        )
        store(meta, info)
        return info

    def open(self, spec, folder, temp):
        raw = temp / "raw.ndjson"
        fresh = self.generate(spec, temp)
        ref, scan = verify.read_catalog(raw, temp, "page", fresh["sha"], piece=True)
        memo, thms = selection(spec, self.rows, ref, self.fixed, fresh["sha"], fresh["used"])
        for n, v in ref.items():
            if v[0] == "axiom" and n not in verify.ALLOWED:
                require(
                    n in self.byname and n not in self.fixed,
                    "unknown or forbidden assumption " + str(n),
                )
        # The pilot references, when shared, must have matching interfaces and bodies.
        for n in self.standard.keys() & ref.keys():
            require(ref[n] == self.standard[n], "Init mismatch")
        for path, data in [
            ("group.json.gz", memo),
            ("reference.json.gz", [[n, *v] for n, v in ref.items()]),
        ]:
            file = folder / path
            if file.exists():
                require(key(load(file)) == key(data), "changed reference on resume")
            else:
                store(file, data)
        if not (folder / "input.json.gz").exists():
            store(folder / "input.json.gz", dict(fresh, scan=scan))
        _, index = self.inputs(spec)
        verify_sources(folder, memo, spec, index, {self.binary["emit"]})
        return ref, memo, thms

    def seal(self, spec, folder, temp, ref, memo):
        stats = inspect(
            folder,
            ref,
            memo,
            spec,
            self.rows,
            self.standard,
            self.fixed,
            self.sigs,
            lambda row: None,
            complete=True,
        )
        stats.update(
            plan=self.pinkey,
            source=digest(folder / "input.json.gz"),
            reference=digest(folder / "reference.json.gz"),
            group=digest(folder / "group.json.gz"),
        )
        self.turn.guard(full=True)
        store(folder / "sealed.json", stats)
        print(
            "SEALED",
            stats["page"],
            stats["owners"],
            "owners",
            stats["pieces"],
            "pieces",
            stats["peak_mb"],
            "MB",
            stats["cpu_s"],
            "CPU s",
            flush=True,
        )
        reset(temp)

    def check(self, spec):
        tag = spec["tag"]
        folder = self.base / "proof" / tag
        folder.mkdir(parents=True, exist_ok=True)
        temp = self.temp / tag
        temp.mkdir(exist_ok=True)
        if (folder / "sealed.json").exists():
            require(load(folder / "sealed.json")["plan"] == self.pinkey, "different prior plan")
            reset(temp)
            return
        ref, memo, thms = self.open(spec, folder, temp)
        bind = key(memo)
        raw = temp / "raw.ndjson"
        split, ids, done = breakdown(folder, memo["groups"])
        if done:
            inspect(
                folder,
                ref,
                memo,
                spec,
                self.rows,
                self.standard,
                self.fixed,
                self.sigs,
                lambda row: None,
                complete=False,
            )
        # A stop after journaling but before unlink must not leak duplicate exports.
        for finished in done.keys() | split.keys():
            (temp / (finished + ".ndjson")).unlink(missing_ok=True)
        fixed_ids = [j for j, n in enumerate(thms) if n in self.fixed]
        while True:
            split, ids, done = breakdown(folder, memo["groups"])
            todo = [(n, g) for n, g in ids.items() if n not in done]
            if not todo:
                self.seal(spec, folder, temp, ref, memo)
                return
            if not self.turn.ready(allowance(spec["kind"], self.turn.stop - self.turn.start)):
                break

            def rank(item):
                names = {thms[i] for i in item[1]}
                ms = {self.rows[self.byname[n]][0] for n in names if n in self.byname}
                return min((i for i, p in enumerate(RISK) if MOD + p in ms), default=100)

            if spec["kind"] in ("application", "core"):
                todo.sort(key=rank)
            name, indices = todo[0]
            filename = temp / (name + ".ndjson")
            if not filename.exists():
                self.turn.guard(full=True, reserve=500_000_000)
                require(digest(raw) == memo["raw"], "changed page export")
                batch = [(n, g) for n, g in todo[:10] if not (temp / (n + ".ndjson")).exists()]
                project(temp, raw, batch, fixed_ids, self.turn)
            wanted = {thms[j] for j in indices}
            print("checking", tag, name, len(wanted), filename.stat().st_size, flush=True)
            try:
                result = prove(
                    filename,
                    temp,
                    tag,
                    name,
                    wanted,
                    ref,
                    self.standard,
                    self.fixed,
                    bind,
                    self.binaries,
                    self.turn,
                )
            except (RuntimeError, ValueError) as err:
                failure = dict(
                    reason=str(err)[-1300:],
                    oversize=isinstance(err, Oversize),
                    raw=memo["raw"],
                    sha=digest(filename),
                    owners=len(indices),
                )
                print(
                    "OVERSIZE" if failure["oversize"] else "REJECTED",
                    tag,
                    name,
                    failure,
                    flush=True,
                )
                store(folder / (name + ".failure.json"), failure)
                if len(indices) == 1:
                    raise
                split[name] = failure
                store(folder / "split.json", split)
                filename.unlink()
                continue
            receipt = folder / (name + ".json.gz")
            done[name] = store(receipt, result)
            store(folder / "current.json", done)
            require(digest(receipt) == done[name], "failed write")
            print(
                "checked",
                tag,
                name,
                len(done),
                "of",
                len(ids),
                peak(result),
                "MB",
                result["nanoda"]["cpu"],
                "CPU s",
                flush=True,
            )
            filename.unlink()
        print("turn boundary", tag, len(done), "pieces", flush=True)

    def run(self, only=(), priority=(), admit_final=False):
        require(not set(only) - {p["tag"] for p in self.plan["pages"]}, "unknown requested page")
        local = permitted(self.base, self.plan, only)
        pending = []
        for p in self.plan["pages"]:
            if not sealed(self.base / "proof" / p["tag"], p, self.pinkey):
                pending.append(p)
                continue
            # Handles a stop after seal publication but before cleanup.
            scratch = self.temp / p["tag"]
            if scratch.exists() and any(scratch.iterdir()):
                reset(scratch)
        if self.queue:
            # Complete a partially checked page before the longest unstarted one.
            priority = sorted(self.queue, key=lambda tag: not (self.base / "proof" / tag).exists())
            if self.stagger:
                priority = stagger(self.turn.root, priority, self.plan)
                # Exclude blocked layouts for this entire turn, even if the
                # previous one finishes with time to spare on this worker.
                local.intersection_update(priority)
        for spec in prioritize(pending, self.rows, priority):
            if spec["tag"] not in local:
                continue
            if spec["kind"] == "final":
                if not admit_final:
                    continue
                require(
                    all(
                        (self.base / "proof" / p["tag"] / "sealed.json").exists()
                        for p in self.plan["pages"][: self.plan["pages"].index(spec)]
                    ),
                    "last two modules require the prefix",
                )
            reserve = allowance(spec["kind"], self.turn.stop - self.turn.start)
            if not self.turn.ready(reserve + 16):
                break
            started = time.time_ns()
            self.check(spec)
            complete = (self.base / "proof" / spec["tag"] / "sealed.json").is_file()
            store(
                self.base / "timing" / f"{started}.json",
                dict(
                    start=started,
                    stop=time.time_ns(),
                    tag=spec["tag"],
                    complete=complete,
                ),
            )
            if not complete:
                break
        print(
            "turn metrics",
            round(time.monotonic() - self.turn.start, 2),
            self.turn.highwater,
            self.turn.lowwater,
            flush=True,
        )


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("base", type=Path)
    parser.add_argument("--only", nargs="*", default=[])
    parser.add_argument("--first", nargs="*", default=[])
    parser.add_argument("--seconds", type=int, default=540)
    parser.add_argument("--admit-final", action="store_true")
    args = parser.parse_args()
    base = args.base.resolve()
    with (base / "driver.lock").open("a+") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        turn = Turn(base, min(args.seconds, 555))
        Work(base, turn).run(args.only, args.first, args.admit_final)


if __name__ == "__main__":
    try:
        main()
    except Resources as e:
        print("RESOURCE STOP", e, flush=True)
        sys.exit(75)
