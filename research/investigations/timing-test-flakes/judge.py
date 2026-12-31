"""Tries a verdict that subtracts the time the program's threads waited for a
processor, on the runtime as it is and on one broken on purpose.

judge.py OUT FAULT SECONDS, from the root of a throwaway checkout. The runtime
is given a report line with that time: the sum over the process's threads of
the second number of /proc/self/task/*/schedstat, read once the root context
has completed, while every thread still exists. SECONDS is the time each load
is measured for; with 0, each cell takes 30 runs."""
import collections, os, re, signal, subprocess, sys, threading, time

out, fault, seconds = sys.argv[1], sys.argv[2], float(sys.argv[3])
os.makedirs(out, exist_ok=True)
BRIDGE = "compiler/src/backend/completion/bridge.c"
WATCH = "    wf_monitor_sighting *sighting = &wf_monitor_sightings[driver->index];\n"
END = "static void wf_drivers_end(void) {\n"
SAMPLE = r'''#include <dirent.h>
static void wf_probe_waited(void) {
    unsigned long wanted = 0;
    if (!wf__sched_setting("WF_SCHED_REPORT", 2ul, &wanted) || wanted != 2u) return;
    unsigned long long sum = 0;
    DIR *tasks = opendir("/proc/self/task");
    for (struct dirent *entry; tasks && (entry = readdir(tasks)) != NULL;) {
        char path[320];
        unsigned long long ran, waited;
        if (entry->d_name[0] == '.') continue;
        snprintf(path, sizeof path, "/proc/self/task/%s/schedstat", entry->d_name);
        FILE *file = fopen(path, "r");
        if (!file) continue;
        if (fscanf(file, "%llu %llu", &ran, &waited) == 2) sum += waited;
        fclose(file);
    }
    if (tasks) closedir(tasks);
    fprintf(stderr, "waited: us=%llu\n", sum / 1000u);
}

'''
FAULTS = {
    "none": [],
    "no-handoff": [("    if (now - sighting->requested < WF_MONITOR_PERIOD_NS) return WF_WATCH_NONE;\n",
                    "    if (now) return WF_WATCH_NONE;\n")],
    "no-monitor": [(WATCH, WATCH + "    if (now) return WF_WATCH_NONE;\n")],
    "no-service-after-a-yield": [("        if (next->disposition == WF_HAND_BACK_FAIR)\n            wf_driver_reap", "        if (0)\n            wf_driver_reap")],
    "no-service-at-takeover": [("    wf_driver_reap(driver, WF_REAP_COMPLETIONS);\n", "")],
}
with open(BRIDGE) as handle:
    text = handle.read()
for old, new in FAULTS[fault] + [(END, SAMPLE + END + "    wf_probe_waited();\n")]:
    assert text.count(old) == 1, old
    text = text.replace(old, new)
if fault == "no-service-at-takeover":
    text = text.replace("enum wf_driver_reap_mode { WF_REAP_COMPLETIONS,", "enum wf_driver_reap_mode { WF_REAP_COMPLETIONS __attribute__((unused)),")
with open(BRIDGE, "w") as handle:
    handle.write(text)
subprocess.run(["cargo", "build", "--manifest-path", "compiler/Cargo.toml", "--profile", "gate",
                "--bin", "whitefootc", "--locked"], check=True)
compiler = os.path.join(os.environ["CARGO_TARGET_DIR"], "gate/whitefootc")

one, two = {"WF_DRIVERS": "1"}, {"WF_DRIVERS": "2"}
adapter = {"WF_DRIVERS": "1", "WF_IO_NO_NATIVE_RING": "1"}
GROW = ["a", "b", "c", "d", "e"]
PROGRAMS = "tests/programs/"
# Name, source, settings, arguments, delay of the byte, limit.
CELLS = [("lone adapter1", PROGRAMS + "lone_timer_writer.wf", adapter, [], .020, 44),
         ("lone ring1", PROGRAMS + "lone_timer_writer.wf", one, [], .020, 44),
         ("lone ring2", PROGRAMS + "lone_timer_writer.wf", two, [], .020, 44),
         ("meeting 1", "research/investigations/timing-test-flakes/ready-meeting.wf", one, [], None, 44),
         ("meeting 2", "research/investigations/timing-test-flakes/ready-meeting.wf", two, [], None, 44),
         ("map 1", PROGRAMS + "sleeper_beside_map_statements.wf", one, [], None, 44),
         ("map 2", PROGRAMS + "sleeper_beside_map_statements.wf", two, [], None, 44),
         ("held 1", PROGRAMS + "sleeper_beside_held_statements.wf", one, GROW, None, 44),
         ("held 2", PROGRAMS + "sleeper_beside_held_statements.wf", two, GROW, None, 44),
         ("read adapter1", PROGRAMS + "read_beside_computation.wf", adapter, [], .040, 84)]
binaries = {}
for sanitizer in ("address", "thread"):
    for source in sorted({cell[1] for cell in CELLS}):
        binary = os.path.join(out, os.path.basename(source)[:-3] + "-" + sanitizer)
        subprocess.run([compiler, "--sanitize", sanitizer, source, "-o", binary], check=True)
        binaries[sanitizer, source] = binary


def run(sanitizer, cell):
    _, source, settings, arguments, delay, _ = cell
    env = dict(os.environ, ASAN_OPTIONS="detect_leaks=0:detect_stack_use_after_return=0", WF_SCHED_REPORT="2", **settings)
    child = subprocess.Popen([binaries[sanitizer, source], *arguments], env=env, stdin=subprocess.PIPE,
                             stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    stop = threading.Timer(10, child.kill)
    stop.start()
    if delay is not None:
        child.stdout.read(1)
        time.sleep(delay)
        try:
            child.stdin.write(b"z")
            child.stdin.close()
        except BrokenPipeError:
            pass
    err = child.stderr.read().decode()
    code = child.wait()
    stop.cancel()
    waited = re.search(r"^waited: us=(\d+)$", err, re.M)
    return code, int(waited[1]) / 1000 if waited else None


for load, command, count in (("alone", None, 0), ("12 loops", ["sh", "-c", "while :; do :; done"], 12),
                             ("32 loops at nice 10", ["nice", "-n", "10", "sh", "-c", "while :; do :; done"], 32)):
    loads = [subprocess.Popen(command, start_new_session=True) for _ in range(count)]
    for sanitizer in ("address", "thread"):
        seen, began, rounds = collections.defaultdict(list), time.monotonic(), 0
        while time.monotonic() - began < seconds if seconds else rounds < 30:
            rounds += 1
            for cell in CELLS:
                # A run that hung ten times says enough.
                if sum(code < 0 for code, _ in seen[cell[0]]) < 10:
                    seen[cell[0]].append(run(sanitizer, cell))
        for name, *_, limit in CELLS:
            results = seen[name]
            idle = [r for r in results if r[0] in (251, 252, 253)]
            judged = [r for r in results if r not in idle]
            over = [r for r in judged if not 0 <= r[0] <= limit]
            # 250 stands for any longer time, so nothing is subtracted from it.
            held = [r for r in over if 0 <= r[0] < 250 and r[1] is not None and r[0] - r[1] <= limit]
            waits = sorted(r[1] for r in judged if r[1] is not None)
            middle = f"{waits[len(waits) // 2]:.1f}/{waits[int(len(waits) * .99)]:.1f}/{waits[-1]:.1f}" if waits else "none"
            print(f"fault={fault} load={load} {sanitizer} {name}: runs {len(judged)}, over {limit}: {len(over)}, of these the host's {len(held)}, "
                  f"failing {len(over) - len(held)}; other outcomes {len(idle)}; waited ms p50/p99/max {middle}; "
                  f"over: {[(c, None if w is None else round(w)) for c, w in sorted(over, key=lambda r: r[0])[:12]]}", flush=True)
    for process in loads:
        os.killpg(process.pid, signal.SIGKILL)
        process.wait()
