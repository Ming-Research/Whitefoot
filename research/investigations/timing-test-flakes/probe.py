import os, re, statistics, subprocess, sys, time

root = os.getcwd()
compiler, out = sys.argv[1], sys.argv[2]
runs = int(sys.argv[3])


def source(name):
    with open(os.path.join(root, "tests/programs", name)) as handle:
        return handle.read()


def replaced(text, old, new):
    assert text.count(old) == 1, old
    return text.replace(old, new)


lone = source("lone_timer_writer.wf")
ready = source("ready_beside_computations.wf")
sleeps_only = replaced(lone, "  if read_late > latest {\n    set latest = read_late;\n  }\n", "")
read_only = replaced(lone, "  let waited = std::time::nanoseconds_from(",
                     "  set latest = 0_u64;\n  let waited = std::time::nanoseconds_from(")

meet = replaced(ready,
    "  let at = now(clock: &clock);\n  atomic gate = &ready {\n    if gate^.go == 0_u64 {\n      set gate^.go = 1_u64;\n      set gate^.written = at;\n    }\n  }\n  let limit",
    "  if leads {\n    if drivers > 1_u64 {\n      let waiting_clock = std::time::clock_share(clock: &clock);\n      let waiting_cell = decision_cell_share(cell: &arrived);\n      let began = now(clock: &clock);\n      let bound = instant_after(instant: began, nanoseconds: 2000000000_u64);\n      spin(clock: move waiting_clock, stop: move waiting_cell, limit: bound);\n    }\n    let at = now(clock: &clock);\n    atomic gate = &ready {\n      set gate^.go = 1_u64;\n      set gate^.written = at;\n    }\n  } else {\n    let seen = claim_written(cell: &arrived);\n  }\n  let at = now(clock: &clock);\n  let limit")
meet = replaced(meet, "ready: Shared<Ready>, drivers: u64) -> result: unit pure waits {",
                "ready: Shared<Ready>, drivers: u64, arrived: DecisionCell, leads: Bool) -> result: unit pure waits {")
meet = replaced(meet, "  let ready = shared_new::<Ready>(value: start);\n",
                "  let ready = shared_new::<Ready>(value: start);\n  let arrived = decision_cell_new();\n")
meet = replaced(meet, "    spawn compute(clock: move other_clock, stop: move other_stop, ready: move other_ready, drivers: drivers);",
                "    let other_arrived = decision_cell_share(cell: &arrived);\n    let follows = False();\n    spawn compute(clock: move other_clock, stop: move other_stop, ready: move other_ready, drivers: drivers, arrived: move other_arrived, leads: follows);")
meet = replaced(meet, "  compute(clock: move root_clock, stop: move root_stop, ready: move root_ready, drivers: drivers);",
                "  let root_arrived = decision_cell_share(cell: &arrived);\n  let leading = True();\n  compute(clock: move root_clock, stop: move root_stop, ready: move root_ready, drivers: drivers, arrived: move root_arrived, leads: leading);")

programs = {"lone": lone, "sleeps": sleeps_only, "read_only": read_only,
            "ready": ready, "meet": meet,
            "read": source("read_beside_computation.wf"),
            "deadline": source("deadline_beside_computation.wf"),
            "cancel": source("cancel_beside_computation.wf")}
os.makedirs(out, exist_ok=True)
built = {}
for sanitizer in ("address", "thread"):
    for name, text in programs.items():
        path = os.path.join(out, f"{name}.wf")
        with open(path, "w") as handle:
            handle.write(text)
        binary = os.path.join(out, f"{name}-{sanitizer}")
        done = subprocess.run([compiler, "--sanitize", sanitizer, path, "-o", binary],
                              capture_output=True, text=True)
        if done.returncode:
            print(f"BUILD FAILED {name} {sanitizer}\n{done.stdout}{done.stderr}")
            continue
        built[name, sanitizer] = binary


def run(binary, settings, written=0, delay=0.0):
    env = dict(os.environ, WF_SCHED_REPORT="2", ASAN_OPTIONS="detect_leaks=0:detect_stack_use_after_return=0", **settings)
    if not written:
        done = subprocess.run([binary], env=env, capture_output=True, timeout=60)
        return done.returncode, done.stderr.decode(), 0.0
    child = subprocess.Popen([binary], env=env, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    seen = 0
    while seen < written:
        got = child.stdout.read1(written - seen)
        if not got:
            break
        seen += len(got)
    began = time.monotonic()
    while time.monotonic() - began < delay:
        time.sleep(delay - (time.monotonic() - began))
    extra = (time.monotonic() - began - delay) * 1000
    try:
        child.stdin.write(b"z")
        child.stdin.close()
    except BrokenPipeError:
        pass
    err = child.stderr.read().decode()
    child.stdout.read()
    return child.wait(timeout=60), err, extra


def total(err, counter, index=None):
    head = "driver: " if index is None else f"driver: index={index} "
    return sum(int(v) for line in err.splitlines() if line.startswith(head)
               for v in re.findall(rf"\b{counter}=(\d+)", line))


def report(label, results, limit):
    codes = sorted(c for c, _, _ in results)
    n = len(codes)
    over = [c for c in codes if not 0 <= c <= limit]
    print(f"{label}: n={n} median={codes[n//2]} p99={codes[int(n*.99)]} max={codes[-1]} over{limit}={len(over)} {over[:12]}"
          f" harness_extra_max_ms={max(e for _, _, e in results):.1f}", flush=True)


def placed(label, results, rule):
    flags = [rule(err) for _, err, _ in results]
    worst = min(sum(flags[i:i + 128]) for i in range(0, max(1, len(flags) - 127)))
    print(f"{label}: placed {sum(flags)}/{len(flags)} fewest_in_128={worst}", flush=True)


def stayed(err):
    return total(err, "stolen_contexts", 1) == 0 and total(err, "borrowed_sleeps", 1) == 0


one_ring = {"WF_DRIVERS": "1"}
one_adapter = {"WF_DRIVERS": "1", "WF_IO_NO_NATIVE_RING": "1"}
two = {"WF_DRIVERS": "2"}
for busy in (0, 4, 8):
    loads = [subprocess.Popen(["sh", "-c", "while :; do :; done"]) for _ in range(busy)]
    try:
        for sanitizer in ("address", "thread"):
            tag = f"busy={busy} {sanitizer}"
            for name in ("lone", "sleeps", "read_only"):
                for route, settings in (("ring1", one_ring), ("adapter1", one_adapter), ("ring2", two)):
                    if (name, sanitizer) in built:
                        report(f"{tag} {name} {route}", [run(built[name, sanitizer], settings, 1, .020) for _ in range(runs)], 44)
            for name in ("ready", "meet"):
                for drivers, settings in (("1", one_ring), ("2", two)):
                    if (name, sanitizer) in built:
                        results = [run(built[name, sanitizer], settings) for _ in range(runs)]
                        report(f"{tag} {name} drivers={drivers}", results, 44)
                        if drivers == "2":
                            placed(f"{tag} {name}", results, lambda e: total(e, "reassignments") > 0)
            for name, written, delay, limit in (("read", 1, .040, 84), ("deadline", 2, 0, 150), ("cancel", 2, 0, 100)):
                if (name, sanitizer) in built:
                    results = [run(built[name, sanitizer], two, written, delay) for _ in range(min(runs, 256))]
                    report(f"{tag} {name} ring2", results, limit)
                    placed(f"{tag} {name}", results, stayed)
    finally:
        for load in loads:
            load.kill()
            load.wait()
