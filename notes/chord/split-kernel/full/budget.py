"""One child at a time, with an absolute free-space floor and a shared scratch cap."""

import os
from pathlib import Path
import shutil
import stat
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import meter
import verify

MAX_MB = 12000
LIMIT = 8_000_000_000
FLOOR = 45_000_000_000
MARGIN = 125_000_000


class Resources(Exception):
    """Stop the turn, without marking the current piece failed."""


class Oversize(RuntimeError):
    """The measured process exceeded the permitted footprint."""


def blocks(path):
    stat = path.lstat()
    return max(stat.st_size, stat.st_blocks * 512)


def space(path, *, link_reserve=0):
    """Never look up a symlink target in another worker's object store."""
    total = blocks(path)
    todo = [path]
    while todo:
        try:
            directory = os.scandir(todo.pop())
        except FileNotFoundError:
            continue  # another worker has just removed its sealed scratch
        with directory:
            for entry in directory:
                try:
                    if link_reserve and entry.is_symlink():
                        total += link_reserve
                        continue
                    info = entry.stat(follow_symlinks=False)
                except FileNotFoundError:
                    continue
                if stat.S_ISDIR(info.st_mode):
                    todo.append(entry.path)
                total += max(info.st_size, info.st_blocks * 512)
    return total


class Turn:
    def __init__(self, base, seconds=555, limit=MAX_MB):
        self.base = base.resolve()
        self.start = time.monotonic()
        self.stop = self.start + seconds
        self.limit = min(limit, MAX_MB, int(os.environ.get("SPLIT_MAX_MB", MAX_MB)))
        if self.limit <= 0:
            raise Resources("invalid per-process limit")
        self.root = self.base.parent.parent if self.base.parent.name == "workers" else self.base
        self.last = 0
        self.exact = 0
        self.link_reserve = max(65536, os.statvfs(self.root).f_frsize)
        self.highwater = 0
        self.lowwater = 1 << 64
        self.guard(full=True)
        verify.run = self.run

    def guard(self, full=False, reserve=0):
        """Guard active writes. Leave room for filesystem allocation granularity."""
        free = shutil.disk_usage(self.base).free
        self.lowwater = min(self.lowwater, free)
        if free < FLOOR + MARGIN + reserve:
            raise Resources(f"free disk {free} below safety threshold before the 45 GB floor")
        if full or time.monotonic() > self.last + 1:
            # Thousands of store links. Charge each 64 KiB between exact
            # samples, and always measure before declaring a space failure.
            precise = full or time.monotonic() > self.exact + 15
            size = space(self.root, link_reserve=0 if precise else self.link_reserve)
            if not precise and size + reserve > LIMIT - MARGIN:
                size = space(self.root)
                precise = True
            if precise:
                self.highwater = max(size, self.highwater)
                self.exact = time.monotonic()
            self.last = time.monotonic()
            if size + reserve > LIMIT - MARGIN:
                raise Resources(f"scratch {size} + {reserve} would approach 8 GB")

    def ready(self, reserve=0):
        return time.monotonic() + reserve < self.stop

    def run(self, cmd, log, *, out=None, cwd=None, env=None, limit_mb=MAX_MB):
        self.guard()
        limit = min(limit_mb, self.limit)
        started = time.monotonic()
        peak = rss = 0
        exceeded = False
        with Path(log).open("wb") as err:
            child = subprocess.Popen(
                cmd,
                stdin=subprocess.DEVNULL,
                stdout=out or err,
                stderr=err,
                cwd=cwd,
                env=env,
                # Keep the shared slot locked if only the parent is stopped.
                close_fds=False,
            )
            try:
                while True:
                    phys, current = meter.memory(child.pid)
                    peak, rss = max(phys, peak), max(current, rss)
                    pid, status, usage = os.wait4(child.pid, os.WNOHANG)
                    if pid:
                        child.returncode = os.waitstatus_to_exitcode(status)
                        break
                    if max(peak, rss) > 1e6 * limit:
                        exceeded = True
                        child.kill()
                    self.guard()
                    time.sleep(0.075)
            except BaseException:
                child.kill()
                child.wait()
                raise
        rss = max(rss, usage.ru_maxrss * (1 if meter.DARWIN else 1024))
        stats = dict(
            exit=child.returncode,
            wall=round(time.monotonic() - started, 3),
            cpu=round(usage.ru_utime + usage.ru_stime, 3),
            rss_mb=round(rss / 1e6, 2),
            footprint_mb=round(peak / 1e6, 2),
        )
        self.guard()
        if exceeded or max(rss, peak) > 1e6 * limit:
            raise Oversize(f"{cmd[0]} {stats}")
        if child.returncode:
            raise RuntimeError(
                f"{cmd[0]} {stats}\n{Path(log).read_bytes()[-1200:].decode(errors='replace')}"
            )
        return stats
