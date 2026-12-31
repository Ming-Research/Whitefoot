"""Builds the compiler with its runtime broken on purpose, one fault at a time,
and counts how many runs of each timing witness notice, on an idle runner.
The runtime's source is embedded in the compiler, so each fault is one build.

broken.py OUT, from the repository root of a throwaway checkout."""
import collections, os, subprocess, sys, time

out = sys.argv[1]
os.makedirs(out, exist_ok=True)
BRIDGE = "compiler/src/backend/completion/bridge.c"
with open(BRIDGE) as handle:
    original = handle.read()
compiler = os.path.join(os.environ["CARGO_TARGET_DIR"], "gate/whitefootc")
WATCH = "    wf_monitor_sighting *sighting = &wf_monitor_sightings[driver->index];\n"
FAULTS = {
    "none": [],
    # The monitor asks a run to yield but never moves its role to a spare.
    "no handoff": [("    if (now - sighting->requested < WF_MONITOR_PERIOD_NS) return WF_WATCH_NONE;\n",
                    "    if (now) return WF_WATCH_NONE;\n")],
    # The monitor neither asks nor moves.
    "no monitor": [(WATCH, WATCH + "    if (now) return WF_WATCH_NONE;\n")],
    # A run that yields is resumed before its driver serves timers and I/O.
    "no service after a yield": [("        if (next->disposition == WF_HAND_BACK_FAIR)\n", "        if (0)\n")],
}
one, two = {"WF_DRIVERS": "1"}, {"WF_DRIVERS": "2"}
adapter = {"WF_DRIVERS": "1", "WF_IO_NO_NATIVE_RING": "1"}
WITNESSES = {
    "lone": ("tests/programs/lone_timer_writer.wf", (adapter, one, two), .020, 44),
    "ready": ("tests/programs/ready_beside_computations.wf", (one, two), None, 44),
    "ready meeting": ("research/investigations/timing-test-flakes/ready-meeting.wf", (one, two), None, 44),
    "map": ("tests/programs/sleeper_beside_map_statements.wf", (one, two), None, 44),
    "held": ("tests/programs/sleeper_beside_held_statements.wf", (one, two), None, 44),
    "read": ("tests/programs/read_beside_computation.wf", (adapter, one, two), .040, 84),
}
for fault, edits in FAULTS.items():
    text = original
    for old, new in edits:
        assert text.count(old) == 1, old
        text = text.replace(old, new)
    with open(BRIDGE, "w") as handle:
        handle.write(text)
    subprocess.run(["cargo", "build", "--manifest-path", "compiler/Cargo.toml", "--profile", "gate",
                    "--bin", "whitefootc", "--locked"], check=True)
    for sanitizer in ("address", "thread"):
        for name, (source, routes, delay, limit) in WITNESSES.items():
            binary = os.path.join(out, name.replace(" ", "-") + "-" + sanitizer)
            subprocess.run([compiler, "--sanitize", sanitizer, source, "-o", binary], check=True)
            for settings in routes:
                codes = []
                for _ in range(40):
                    env = dict(os.environ, ASAN_OPTIONS="detect_leaks=0:detect_stack_use_after_return=0", **settings)
                    child = subprocess.Popen([binary], env=env, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
                    if delay is not None:
                        child.stdout.read(1)
                        time.sleep(delay)
                    try:
                        child.stdin.write(b"z")
                        child.stdin.close()
                    except BrokenPipeError:
                        pass
                    child.stdout.read()
                    codes.append(child.wait(timeout=60))
                print(f"fault={fault} {sanitizer} {name} {settings}: {sum(not 0 <= c <= limit for c in codes)}/40 over {limit}; "
                      f"{sorted(collections.Counter(codes).items())}", flush=True)
with open(BRIDGE, "w") as handle:
    handle.write(original)
