"""One child at a time. Decimal MB. Never keep a successful result after a failed check."""

import ctypes
import os
from pathlib import Path
import subprocess
import sys
import time

DARWIN = sys.platform == "darwin"
if DARWIN:
    proc = ctypes.CDLL("/usr/lib/libproc.dylib").proc_pid_rusage


def memory(pid):
    if DARWIN:
        # rusage_info_v4's ri_lifetime_max_phys_footprint (including the 16-byte UUID).
        data = (ctypes.c_uint64 * 128)()
        if proc(pid, 4, ctypes.byref(data)) == 0:
            return data[30], data[8]
    else:
        try:
            for line in Path(f"/proc/{pid}/status").read_text().splitlines():
                if line.startswith("VmHWM:"):
                    return int(line.split()[1]) * 1024, 0
        except (OSError, ValueError):
            pass
    return 0, 0


def footprint(pid):
    return memory(pid)[0]


def run(cmd, log, *, out=None, cwd=None, env=None, limit_mb=12000):
    started = time.monotonic()
    with Path(log).open("wb") as err:
        child = subprocess.Popen(
            cmd, stdin=subprocess.DEVNULL, stdout=out or err, stderr=err, cwd=cwd, env=env
        )
        peak = 0
        try:
            while True:
                physical, resident = memory(child.pid)
                peak = max(peak, physical)
                pid, status, usage = os.wait4(child.pid, os.WNOHANG)
                if pid:
                    child.returncode = os.waitstatus_to_exitcode(status)
                    break
                if max(peak, resident) > 1e6 * limit_mb:
                    child.kill()
                time.sleep(0.1)
        except BaseException:
            child.kill()
            child.wait()
            raise
    stats = dict(
        exit=child.returncode,
        wall=round(time.monotonic() - started, 3),
        cpu=round(usage.ru_utime + usage.ru_stime, 3),
        rss_mb=round(usage.ru_maxrss * (1 if DARWIN else 1024) / 1e6, 2),
        footprint_mb=round(peak / 1e6, 2),
    )
    if child.returncode or max(stats["rss_mb"], stats["footprint_mb"]) > limit_mb:
        raise RuntimeError(
            f"{cmd[0]} {stats}\n{Path(log).read_bytes()[-1200:].decode(errors='replace')}"
        )
    return stats
