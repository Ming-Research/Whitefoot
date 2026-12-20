"""Drive a guard's `run` on `true` in a loop and count what its drain check absorbed.

usage: python3 -I -B stress.py GUARD_FILE SECONDS 2>/dev/null
"""
import importlib.util
import os
from pathlib import Path
import sys
import tempfile
import time


def load(path):
    spec = importlib.util.spec_from_file_location("stress_guard", path)
    guard = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = guard
    spec.loader.exec_module(guard)
    return guard


def transient(error):
    return "still has live processes" in str(error) or "No such device" in str(error)


guard = load(sys.argv[1])
seconds = float(sys.argv[2])
counts = {"iterations": 0, "refusals": 0, "first_reads_transient": 0, "absorbed": 0, "bad_status": 0}
longest = 0.0
current = {"transient": False}
scope_drain_evidence = guard.scope_drain_evidence
drained = guard.drained


def counting_evidence(*args):
    try:
        return scope_drain_evidence(*args)
    except guard.Refusal as error:
        if transient(error):
            current["transient"] = True
        raise


def counting_drained(record):
    global longest
    current["transient"] = False
    started = time.monotonic()
    try:
        evidence = drained(record)
    except guard.Refusal:
        counts["refusals"] += 1
        if current["transient"]:
            counts["first_reads_transient"] += 1
        raise
    waited = time.monotonic() - started
    if current["transient"]:
        counts["first_reads_transient"] += 1
        counts["absorbed"] += 1
        longest = max(longest, waited)
    return evidence


guard.scope_drain_evidence = counting_evidence
guard.drained = counting_drained
with tempfile.TemporaryDirectory() as root:
    lock = Path(root) / "host.lock"
    os.environ["WHITEFOOT_CHECK_LOCK_DIR"] = str(lock)
    end = time.monotonic() + seconds
    while time.monotonic() < end:
        counts["iterations"] += 1
        try:
            status = guard.run(lock, "run", "stress", ["true"])
        except Exception as error:
            if counts["bad_status"] < 3:
                print(f"run raised {error!r}", flush=True)
            status = -1
        if status != 0:
            counts["bad_status"] += 1
print(f"stress {Path(sys.argv[1]).name}: {counts} longest_absorbed_wait_ms={longest * 1000:.1f}", flush=True)
