"""Repeats the timing witnesses for a time beside a load and says, for each
late run, what the kernel did with the program's threads.

attribute.py COMPILER OUT SANITIZER LOAD SECONDS, LOAD being `corpus` (the
sanitized corpus programs, repeated), `alone`, or a number of busy loops.

A bpftrace program prints, for the threads of a witness, each wait over 1 ms
for a processor (W: woken or preempted, until switched in), each sleep over
8 ms (S), each stretch on a processor over 5 ms (R), and, for every processor,
each gap over 4 ms between 1 ms timer ticks (C: the host held the virtual
processor)."""
import os, signal, subprocess, sys, time

compiler, out, sanitizer, load, seconds = sys.argv[1:6]
os.makedirs(out, exist_ok=True)
SOURCES = {"lone": "lone_timer_writer.wf", "ready": "ready_beside_computations.wf",
           "map": "sleeper_beside_map_statements.wf", "held": "sleeper_beside_held_statements.wf",
           "read": "read_beside_computation.wf"}
for name, source in SOURCES.items():
    subprocess.run([compiler, "--sanitize", sanitizer, os.path.join("tests/programs", source),
                    "-o", os.path.join(out, "zz-" + name)], check=True)

# A preempted thread leaves with state 0, or with 0x100 where the kernel marks it.
trace = r'''
tracepoint:sched:sched_wakeup, tracepoint:sched:sched_wakeup_new
  /strncmp(args->comm, "zz-", 3) == 0/ {
  $o = @off[args->pid];
  if ($o != 0) {
    if (nsecs - $o > 8000000) { printf("S %llu %llu %d\n", $o, nsecs, args->pid); }
    delete(@off[args->pid]);
  }
  @since[args->pid] = nsecs;
}
tracepoint:sched:sched_switch {
  if (strncmp(args->prev_comm, "zz-", 3) == 0) {
    $n = @on[args->prev_pid];
    if ($n != 0 && nsecs - $n > 5000000) { printf("R %llu %llu %d\n", $n, nsecs, args->prev_pid); }
    delete(@on[args->prev_pid]);
    if ((args->prev_state & 0xff) == 0) { @since[args->prev_pid] = nsecs; } else { @off[args->prev_pid] = nsecs; }
  }
  if (strncmp(args->next_comm, "zz-", 3) == 0) {
    $f = @since[args->next_pid];
    if ($f != 0) {
      if (nsecs - $f > 1000000) { printf("W %llu %llu %d\n", $f, nsecs, args->next_pid); }
      delete(@since[args->next_pid]);
    }
    @on[args->next_pid] = nsecs;
  }
}
profile:hz:1000 {
  $l = @tick[cpu];
  if ($l != 0 && nsecs - $l > 4000000) { printf("C %llu %llu %d\n", $l, nsecs, cpu); }
  @tick[cpu] = nsecs;
}
END { clear(@since); clear(@on); clear(@off); clear(@tick); }
'''
events = os.path.join(out, "events")
tracer = subprocess.Popen(["sudo", "bpftrace", "-o", events, "-e", trace])
time.sleep(10)
assert tracer.poll() is None, "the tracer did not start"

if load == "corpus":
    part = "asan-programs" if sanitizer == "address" else "tsan-programs"
    command = f"while :; do make -C compiler test-sanitized-part PART={part}; done > {out}/corpus.log 2>&1"
    loads = [subprocess.Popen(["sh", "-c", command], start_new_session=True)]
else:
    loads = [subprocess.Popen(["sh", "-c", "while :; do :; done"], start_new_session=True)
             for _ in range(0 if load == "alone" else int(load))]

one, two = {"WF_DRIVERS": "1"}, {"WF_DRIVERS": "2"}
adapter = {"WF_DRIVERS": "1", "WF_IO_NO_NATIVE_RING": "1"}
GROW = ["a", "b", "c", "d", "e"]
# Name, route, settings, arguments, output bytes awaited before the delay, delay.
cells = [("lone", "adapter1", adapter, [], 1, .020), ("lone", "ring1", one, [], 1, .020), ("lone", "ring2", two, [], 1, .020),
         ("ready", "1", one, [], 0, 0), ("ready", "2", two, [], 0, 0),
         ("map", "1", one, [], 0, 0), ("map", "2", two, [], 0, 0),
         ("held", "1", one, GROW, 0, 0), ("held", "2", two, GROW, 0, 0), ("read", "adapter1", adapter, [], 1, .040)]
runs, began = [], time.monotonic()
while time.monotonic() - began < float(seconds):
    for name, route, settings, arguments, awaited, delay in cells:
        env = dict(os.environ, ASAN_OPTIONS="detect_leaks=0:detect_stack_use_after_return=0", WF_SCHED_REPORT="2", **settings)
        start = time.monotonic_ns()
        child = subprocess.Popen([os.path.join(out, "zz-" + name), *arguments], env=env, stdin=subprocess.PIPE,
                                 stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        extra = 0.0
        if awaited:
            child.stdout.read(awaited)
            seen = time.monotonic_ns()
            time.sleep(delay)
            extra = (time.monotonic_ns() - seen) / 1e6 - delay * 1e3
            try:
                child.stdin.write(b"z")
                child.stdin.close()
            except BrokenPipeError:
                pass
        err = child.stderr.read().decode()
        child.stdout.read()
        code = child.wait(timeout=60)
        # The read witness exits with the read's whole duration.
        late = code - 40 if name == "read" and 40 <= code < 250 else code
        runs.append((name, route, late, start, time.monotonic_ns(), extra, err))
for process in loads:
    os.killpg(process.pid, signal.SIGKILL)
    process.wait()
subprocess.run(["sudo", "kill", "-INT", str(tracer.pid)])
tracer.wait()

seen = []
with open(events) as handle:
    for line in handle:
        parts = line.split()
        if len(parts) == 4 and parts[0] in ("W", "S", "R", "C"):
            seen.append((parts[0], int(parts[1]), int(parts[2]), int(parts[3])))
for name, route, *_ in cells:
    codes = sorted(r[2] for r in runs if r[:2] == (name, route))
    n = len(codes)
    print(f"{sanitizer} load={load} {name} {route}: n={n} p50={codes[n//2]} p99={codes[int(n*.99)]} p99.9={codes[int(n*.999)]} "
          f"max={codes[-1]} over20={sum(not 0 <= c <= 20 for c in codes)} over44={sum(not 0 <= c <= 44 for c in codes)}")
gaps = [(e[2] - e[1]) / 1e6 for e in seen if e[0] == "C"]
print(f"{sanitizer} load={load} processor gaps over 4 ms: {len(gaps)}, longest {max(gaps, default=0):.0f} ms")
for name, route, code, start, end, extra, err in sorted((r for r in runs if not 0 <= r[2] <= 20), key=lambda r: -r[2])[:25]:
    drivers = " | ".join(line for line in err.splitlines() if line.startswith("driver: "))
    print(f"late {name} {route} {code} ms, run {(end - start) / 1e6:.0f} ms, writer {extra:.1f} ms late, {drivers}")
    inside = [e for e in seen if e[2] >= start and e[1] <= end and e[2] - e[1] > 3000000]
    for kind, a, b, who in sorted(inside, key=lambda e: e[1])[:40]:
        print(f"   {kind} {who} from {(a - start) / 1e6:.1f} for {(b - a) / 1e6:.1f}")
