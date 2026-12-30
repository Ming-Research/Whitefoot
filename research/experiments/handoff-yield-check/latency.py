"""One piece of the measurement `handoff-latency` (measure/handoff-latency) in
one side, for the pieces that time a witness program.

    python3 latency.py PIECE IMAGE ROWS DETAILS

PIECE is ready-1, ready-2, poll-ring-1, poll-noring-1, poll-ring-2, turn-1,
own-c1, own-c2, take-c1 or take-c2 and IMAGE the program it runs. Every metric
of the measurement is written to ROWS as `metric,value`, 0 where the piece has
none, and each run to DETAILS, one line of tab-separated values.
"""

import os
import re
import select
import statistics
import subprocess
import sys
import time

METRICS = ("attempts", "over3", "max_ms", "median_ms", "reassigned", "ns", "yields", "reassignments")
WANTED = 64
# The status in milliseconds over which an attempt is late (a start within 4 ms
# reads 3 or less), and how many late attempts end a ready piece: the row
# already shows the failure, and each late attempt takes two seconds.
LATE = 3
ENOUGH_LATE = 8
FIXED_MILLIS = 3000
# How long one run may take, the wait for its first output byte included.
RUN_SECONDS = 60


def fail(message):
    sys.exit(f"handoff-latency: {message}")


def counter(stderr, name):
    return sum(int(value) for value in re.findall(rf"\b{name}=(\d+)", stderr))


def run(image, cpus, drivers, args=(), no_ring=False, feed=None):
    env = dict(os.environ, WF_DRIVERS=str(drivers), WF_SCHED_REPORT="2")
    env.pop("WF_IO_NO_NATIVE_RING", None)
    if no_ring:
        env["WF_IO_NO_NATIVE_RING"] = "1"
    began = time.monotonic_ns()
    deadline = time.monotonic() + RUN_SECONDS
    process = subprocess.Popen(["taskset", "-c", cpus, image, *args], env=env,
                               stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    try:
        # Read from the descriptor, so `communicate` below gets all that follows this byte.
        if feed is not None:
            if not select.select([process.stdout], [], [], RUN_SECONDS)[0]:
                raise subprocess.TimeoutExpired(image, RUN_SECONDS)
            if os.read(process.stdout.fileno(), 1):
                time.sleep(feed)
                try:
                    process.stdin.write(b"z")
                    process.stdin.flush()
                except BrokenPipeError:
                    pass
        out, err = process.communicate(timeout=max(0, deadline - time.monotonic()))
    except subprocess.TimeoutExpired:
        process.kill()
        process.communicate()
        fail(f"{image} did not end within {RUN_SECONDS} s")
    wall_ms = (time.monotonic_ns() - began) / 1e6
    return process.returncode, out.decode("utf-8", "replace"), err.decode("utf-8", "replace"), wall_ms


def attempt_row(details, index, status, stderr, wall_ms):
    print(index, status, counter(stderr, "reassignments"), counter(stderr, "yield_requests"),
          f"{wall_ms:.3f}", sep="\t", file=details)


def latency_row(values, statuses):
    values["attempts"] = len(statuses)
    values["over3"] = sum(status > LATE for status in statuses)
    values["max_ms"] = max(statuses)
    values["median_ms"] = statistics.median(statuses)


def ready(image, drivers, values, details):
    statuses, qualified, late = [], 0, 0
    while qualified < WANTED and len(statuses) < 2 * WANTED and late < ENOUGH_LATE:
        status, _, stderr, wall_ms = run(image, "0-3", drivers)
        if not 0 <= status <= 250:
            fail(f"ready ended with {status}: {stderr}")
        statuses.append(status)
        moved = counter(stderr, "reassignments") > 0
        values["reassigned"] += moved
        qualified += drivers == 1 or moved
        late += status > LATE
        attempt_row(details, len(statuses), status, stderr, wall_ms)
    latency_row(values, statuses)


def poll(image, drivers, no_ring, values, details):
    statuses = []
    for index in range(1, WANTED + 1):
        status, _, stderr, wall_ms = run(image, "0-3", drivers, no_ring=no_ring, feed=0.020)
        if not 0 <= status <= 250:
            fail(f"poll ended with {status}: {stderr}")
        statuses.append(status)
        attempt_row(details, index, status, stderr, wall_ms)
    latency_row(values, statuses)


def turn(image, values, details):
    walls = []
    for index in range(1, WANTED + 1):
        status, _, stderr, wall_ms = run(image, "0-3", 1)
        if status != 0:
            fail(f"turn ended with {status}: {stderr}")
        walls.append(wall_ms)
        attempt_row(details, index, status, stderr, wall_ms)
    values["attempts"] = len(walls)
    values["max_ms"] = max(walls)
    values["median_ms"] = statistics.median(walls)


def fixed(image, contexts, values, details):
    cpus = "2" if contexts == 1 else "2,3"
    status, out, stderr, _ = run(image, cpus, contexts, args=(str(contexts), str(FIXED_MILLIS)))
    fields = dict(word.split("=", 1) for word in out.split() if "=" in word)
    if (status != 0 or fields.get("wrong") != "0" or fields.get("contexts") != str(contexts)
            or fields.get("drivers") != str(contexts)):
        fail(f"{image} ended with {status} and printed {out!r}: {stderr}")
    print(out.strip(), file=details)
    values["ns"] = int(fields["ns"]) * contexts / int(fields["ops"])


def main(piece, image, rows, details_path):
    values = dict.fromkeys(METRICS, 0)
    with open(details_path, "w", encoding="utf-8") as details:
        if piece in ("ready-1", "ready-2"):
            ready(image, int(piece[-1]), values, details)
        elif piece in ("poll-ring-1", "poll-noring-1", "poll-ring-2"):
            poll(image, int(piece[-1]), "noring" in piece, values, details)
        elif piece == "turn-1":
            turn(image, values, details)
        elif piece in ("own-c1", "own-c2", "take-c1", "take-c2"):
            fixed(image, int(piece[-1]), values, details)
        else:
            fail(f"no piece {piece}")
    with open(rows, "w", encoding="utf-8") as out:
        for name in METRICS:
            out.write(f"{name},{values[name]}\n")


if __name__ == "__main__":
    if len(sys.argv) != 5:
        sys.exit(__doc__)
    main(*sys.argv[1:])
