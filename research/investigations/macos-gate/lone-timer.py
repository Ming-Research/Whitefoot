#!/usr/bin/env python3
"""Run tests/programs/lone_timer_writer.wf's image as the contexts test does.

Usage: lone-timer.py IMAGE RUNS CONCURRENCY DRIVERS
Each run sends one byte 20 ms after the image's first output byte; the exit
status is the image's largest lateness in milliseconds. Prints the spread.
"""
import os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

image, runs, concurrency, drivers = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]


slept = []


def one(_):
    env = dict(os.environ, WF_DRIVERS=drivers)
    child = subprocess.Popen([image], stdin=subprocess.PIPE, stdout=subprocess.PIPE, env=env)
    child.stdout.read(1)
    before = time.monotonic()
    if "--spin" in sys.argv:
        while time.monotonic() - before < 0.020:
            pass
    else:
        time.sleep(0.020)
    slept.append((time.monotonic() - before) * 1000 - 20)
    child.stdin.write(b"z")
    child.stdin.close()
    return child.wait(timeout=60)


with ThreadPoolExecutor(concurrency) as pool:
    codes = sorted(pool.map(one, range(runs)))
print(f"drivers={drivers} concurrency={concurrency} runs={runs} min={codes[0]} "
      f"median={codes[runs // 2]} p90={codes[runs * 9 // 10]} p99={codes[runs * 99 // 100]} "
      f"max={codes[-1]} over44={sum(c > 44 for c in codes)}")
slept.sort()
print(f"  harness sleep late ms: median={slept[runs // 2]:.0f} p90={slept[runs * 9 // 10]:.0f} max={slept[-1]:.0f}")
