"""Repeats the sleeping-reader witness, and its two halves, beside a load and
attributes each late run: a bpftrace program prints every time a thread of a
witness stayed runnable without a processor for more than 5 ms."""
import os, subprocess, sys, time

root = os.getcwd()
compiler, out = sys.argv[1], sys.argv[2]
os.makedirs(out, exist_ok=True)


def replaced(text, old, new):
    assert text.count(old) == 1, old
    return text.replace(old, new)


with open(os.path.join(root, "tests/programs/lone_timer_writer.wf")) as handle:
    lone = handle.read()
programs = {
    "zz-lone": lone,
    "zz-sleeps": replaced(lone, "  if read_late > latest {\n    set latest = read_late;\n  }\n", ""),
    "zz-read": replaced(lone, "  let waited = std::time::nanoseconds_from(",
                        "  set latest = 0_u64;\n  let waited = std::time::nanoseconds_from("),
}
for name, text in programs.items():
    path = os.path.join(out, name + ".wf")
    with open(path, "w") as handle:
        handle.write(text)
    subprocess.run([compiler, "--sanitize", "address", path, "-o", os.path.join(out, name)], check=True)

trace = r'''
tracepoint:sched:sched_wakeup, tracepoint:sched:sched_wakeup_new
  /strncmp(args->comm, "zz-", 3) == 0/ { @since[args->pid] = nsecs; }
tracepoint:sched:sched_switch {
  if (args->prev_state == 0 && strncmp(args->prev_comm, "zz-", 3) == 0) { @since[args->prev_pid] = nsecs; }
  $from = @since[args->next_pid];
  if ($from != 0) {
    if (nsecs - $from > 5000000) { printf("W %llu %llu %d %s\n", $from, nsecs, args->next_pid, args->next_comm); }
    delete(@since[args->next_pid]);
  }
}
END { clear(@since); }
'''
events = os.path.join(out, "events")
tracer = subprocess.Popen(["sudo", "bpftrace", "-o", events, "-e", trace])
time.sleep(10)
assert tracer.poll() is None, "the tracer did not start"

load = sys.argv[3]
if load == "corpus":
    loads = [subprocess.Popen("for i in 1 2 3; do make -C compiler test-sanitized-part PART=asan-programs; done > " + out + "/corpus.log 2>&1", shell=True)]
else:
    loads = [subprocess.Popen(["sh", "-c", "while :; do :; done"]) for _ in range(int(load))]
routes = {"adapter1": {"WF_DRIVERS": "1", "WF_IO_NO_NATIVE_RING": "1"}, "ring1": {"WF_DRIVERS": "1"}, "ring2": {"WF_DRIVERS": "2"}}
runs, began_all = [], time.monotonic()
while (loads[0].poll() is None) if load == "corpus" else (time.monotonic() - began_all < 240):
    for name in programs:
        for route, settings in routes.items():
            env = dict(os.environ, ASAN_OPTIONS="detect_leaks=0:detect_stack_use_after_return=0", WF_SCHED_REPORT="2", **settings)
            start = time.monotonic_ns()
            child = subprocess.Popen([os.path.join(out, name)], env=env, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            child.stdout.read1(1)
            seen = time.monotonic_ns()
            time.sleep(.020)
            wrote = time.monotonic_ns()
            try:
                child.stdin.write(b"z")
                child.stdin.close()
            except BrokenPipeError:
                pass
            err = child.stderr.read().decode()
            child.stdout.read()
            code = child.wait(timeout=60)
            runs.append((name, route, code, start, time.monotonic_ns(), (wrote - seen) / 1e6, err))
for process in loads:
    if load != "corpus":
        process.kill()
    process.wait()
subprocess.run(["sudo", "kill", "-INT", str(tracer.pid)])
tracer.wait()
waits = []
with open(events) as handle:
    for line in handle:
        parts = line.split()
        if len(parts) == 5 and parts[0] == "W":
            waits.append((int(parts[1]), int(parts[2]), parts[4]))
for name in programs:
    for route in routes:
        chosen = [r for r in runs if r[0] == name and r[1] == route]
        codes = sorted(r[2] for r in chosen)
        over = [r for r in chosen if not 0 <= r[2] <= 44]
        print(f"load={load} {name} {route}: n={len(codes)} median={codes[len(codes)//2]} p99={codes[int(len(codes)*.99)]} max={codes[-1]} over44={len(over)}")
for r in sorted((r for r in runs if r[2] > 30), key=lambda r: -r[2])[:30]:
    name, route, code, start, end, extra, err = r
    inside = [(b - a) / 1e6 for a, b, comm in waits if comm == name and a >= start and b <= end]
    drivers = " | ".join(l for l in err.splitlines() if l.startswith("driver: "))
    print(f"late {name} {route} {code} ms: run {(end-start)/1e6:.0f} ms, writer delay {extra:.1f} ms, "
          f"runnable waits ms {[round(w, 1) for w in sorted(inside, reverse=True)[:8]]} sum {sum(inside):.0f} [{drivers}]")
