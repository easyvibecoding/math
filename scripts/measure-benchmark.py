"""Wait for a quiet host and record CPU load on both sides of a benchmark."""

import argparse
import ctypes
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import platform
import subprocess
import time


def cpu_ticks():
    if platform.system() == "Darwin":
        lib = ctypes.CDLL("/usr/lib/libSystem.B.dylib")
        lib.mach_host_self.restype = ctypes.c_uint32
        values = (ctypes.c_uint32 * 4)()
        count = ctypes.c_uint32(4)
        if lib.host_statistics(lib.mach_host_self(), 3, ctypes.byref(values), ctypes.byref(count)):
            raise RuntimeError("host_statistics failed")
        return values[2], sum(values)
    if platform.system() == "Linux":
        with open("/proc/stat", encoding="ascii") as stream:
            ticks = list(map(int, stream.readline().split()[1:9]))
        return ticks[3], sum(ticks)
    raise RuntimeError("CPU tick sampling requires macOS or Linux")


def sample():
    idle, total = cpu_ticks()
    time.sleep(1)
    next_idle, next_total = cpu_ticks()
    return {
        "utc": datetime.now(timezone.utc).isoformat(timespec="seconds"),
        "idle_percent": round(100 * (next_idle - idle) / (next_total - total), 3),
        "load_average": list(os.getloadavg()),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--label", required=True)
    parser.add_argument("--receipt", required=True, type=Path)
    parser.add_argument("--idle", type=float, default=85)
    parser.add_argument("--wait-seconds", type=int, default=300)
    parser.add_argument("command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.command[1:] if args.command[:1] == ["--"] else args.command
    if not command or not 0 <= args.idle <= 100 or args.wait_seconds < 2:
        parser.error("provide a command, an idle threshold in [0, 100], and at least two seconds to wait")
    started = time.monotonic()
    quiet = []
    last = None
    while time.monotonic() - started < args.wait_seconds and len(quiet) < 2:
        last = sample()
        if last["idle_percent"] >= args.idle:
            quiet.append(last)
        else:
            quiet.clear()
    report = {
        "label": args.label, "platform": platform.platform(), "cores": os.cpu_count(),
        "idle_threshold_percent": args.idle, "wait_s": round(time.monotonic() - started, 3),
        "sample_before": quiet, "last_wait_sample": last,
    }
    if len(quiet) < 2:
        report["status"] = "waited_without_quiet_host"
        args.receipt.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        return 3
    start_run = time.perf_counter()
    result = subprocess.run(command, check=False)
    report["elapsed_s_including_process_startup"] = time.perf_counter() - start_run
    report["return_code"] = result.returncode
    report["sample_after"] = [sample(), sample()]
    report["status"] = "ran" if result.returncode == 0 else "command_failed"
    args.receipt.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    return result.returncode


if __name__ == "__main__":
    raise SystemExit(main())
