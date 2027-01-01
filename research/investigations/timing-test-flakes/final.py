"""Checks the changed witnesses and verdict on the final code.

final.py ready|control COMPILER OUT, from the root of the checkout.
`ready` makes 200 runs of the ready witness at two drivers under each
sanitizer, idle and beside 8 busy loops. `control` pins a witness and busy
loops to one processor until 20 runs are over the limit, and judges each by
the limit alone and by the verdict of compiler/tests/programs/timing.rs."""
import os, re, subprocess, sys, threading, time

mode, compiler, out = sys.argv[1], sys.argv[2], sys.argv[3]
os.makedirs(out, exist_ok=True)
PROGRAMS = "tests/programs/"


def build(source, sanitizer):
    binary = os.path.join(out, f"{source}-{sanitizer}")
    subprocess.run([compiler, "--sanitize", sanitizer, PROGRAMS + source + ".wf", "-o", binary], check=True)
    return binary


def thread_waited():
    with open("/proc/thread-self/schedstat") as handle:
        return int(handle.read().split()[1]) / 1e6


def run(binary, settings, delay=None, pin=()):
    """The status, the program's wait and the input's delay, both in ms, and the report."""
    env = dict(os.environ, ASAN_OPTIONS="detect_leaks=0:detect_stack_use_after_return=0", WF_SCHED_REPORT="2", **settings)
    before = thread_waited()
    child = subprocess.Popen([*pin, binary], env=env, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    stop = threading.Timer(60, child.kill)
    stop.start()
    late = 0.0
    if delay is not None:
        child.stdout.read1(1)
        at, observed = time.monotonic(), thread_waited() - before
        time.sleep(delay)
        try:
            child.stdin.write(b"z")
            child.stdin.close()
        except BrokenPipeError:
            pass
        late = max(0.0, (time.monotonic() - at - delay) * 1000) + observed
    err = child.stderr.read().decode()
    code = child.wait()
    stop.cancel()
    waited = re.search(r"^waited: us=(\d+)$", err, re.M)
    return code, int(waited[1]) / 1000 if waited else None, late, err


def loads(count, pin=()):
    return [subprocess.Popen([*pin, "sh", "-c", "while :; do :; done"]) for _ in range(count)]


def stop(processes):
    for process in processes:
        process.kill()
        process.wait()


def held(code, waited, late):
    return 44 < code < 250 and code - 44 <= (waited or 0) + late


if mode == "ready":
    for sanitizer in ("address", "thread"):
        binary = build("ready_beside_computations", sanitizer)
        for count in (0, 8):
            busy = loads(count)
            results = [run(binary, {"WF_DRIVERS": "2"}) for _ in range(200)]
            stop(busy)
            handed = sum(any(int(n) for n in re.findall(r"\breassignments=(\d+)", r[3])) for r in results)
            failing = [r[0] for r in results if not (0 <= r[0] <= 44 or held(r[0], r[1], r[2]))]
            excused = sum(held(r[0], r[1], r[2]) for r in results)
            print(f"{sanitizer} beside {count} loops: {handed}/200 handed over, largest {max(r[0] for r in results)} ms, "
                  f"excused {excused}, failing {len(failing)} {failing[:10]}, "
                  f"without a wait {sum(r[1] is None for r in results)}", flush=True)
            for code, _, _, err in [r for r in results if not any(int(n) for n in re.findall(r"\breassignments=(\d+)", r[3]))][:2]:
                print(f"needed no handoff, status {code}:\n{err}", flush=True)
else:
    pin = ("taskset", "-c", "0")
    witnesses = [("lone adapter1", build("lone_timer_writer", "address"), {"WF_DRIVERS": "1", "WF_IO_NO_NATIVE_RING": "1"}, .020),
                 ("map 1", build("sleeper_beside_map_statements", "address"), {"WF_DRIVERS": "1"}, None),
                 ("ready 1", build("ready_beside_computations", "address"), {"WF_DRIVERS": "1"}, None)]
    late_runs, made, began = [], 0, time.monotonic()
    for count in (2, 4, 8, 12, 16, 24, 32, 48):
        busy = loads(count, pin)
        found, since = 0, time.monotonic()
        # Stays at a load that gives late runs, and leaves one that does not.
        while len(late_runs) < 20 and time.monotonic() - since < (900 if found >= 2 else 90):
            for name, binary, settings, delay in witnesses:
                code, waited, late, _ = run(binary, settings, delay, pin)
                made += 1
                if 44 < code < 250:
                    found += 1
                    late_runs.append((count, name, code, waited, late))
        stop(busy)
        print(f"{count} loops: {found} late runs of {made} made so far, {time.monotonic() - since:.0f} s", flush=True)
        if len(late_runs) >= 20 or time.monotonic() - began > 1500:
            break
    for count, name, code, waited, late in late_runs:
        print(f"{count} loops, {name}: {code} ms late, waited {waited} ms, input {late:.1f} ms late; "
              f"by the limit alone: late; by the verdict: {'skipped' if held(code, waited, late) else 'late'}")
    print(f"total {len(late_runs)} late runs; with a wait above zero {sum(bool(w) for _, _, _, w, _ in late_runs)}; "
          f"late by the verdict {sum(not held(c, w, i) for _, _, c, w, i in late_runs)}; "
          f"late by the limit alone {len(late_runs)}")
