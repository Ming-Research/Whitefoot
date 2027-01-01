"""handoffs.py COMPILER SOURCE OUT: 400 runs of the ready witness at two
drivers under each sanitizer, idle and beside 8 busy loops, and the reports of
the runs that needed no role handoff."""
import os, re, subprocess, sys

compiler, source, out = sys.argv[1:]
for sanitizer in ("address", "thread"):
    subprocess.run([compiler, "--sanitize", sanitizer, source, "-o", out], check=True)
    env = dict(os.environ, WF_DRIVERS="2", WF_SCHED_REPORT="2", ASAN_OPTIONS="detect_leaks=0:detect_stack_use_after_return=0")
    for count in (0, 8):
        loads = [subprocess.Popen(["sh", "-c", "while :; do :; done"]) for _ in range(count)]
        without = []
        for _ in range(400):
            done = subprocess.run([out], env=env, capture_output=True, timeout=60)
            err = done.stderr.decode()
            if not any(int(n) for n in re.findall(r"\breassignments=(\d+)", err)):
                without.append((done.returncode, err))
        for load in loads:
            load.kill()
            load.wait()
        print(f"{sanitizer} beside {count} loops: {len(without)} of 400 runs needed no handoff", flush=True)
        for code, err in without[:2]:
            print(f"status {code}\n{err}", flush=True)
