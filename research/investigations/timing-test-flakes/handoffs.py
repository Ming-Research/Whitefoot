"""handoffs.py LABEL COMPILER SOURCE OUT: 400 runs of the ready witness at two
drivers under ThreadSanitizer, and the reports of the runs that needed no
role handoff."""
import os, re, subprocess, sys

label, compiler, source, out = sys.argv[1:]
subprocess.run([compiler, "--sanitize", "thread", source, "-o", out], check=True)
env = dict(os.environ, WF_DRIVERS="2", WF_SCHED_REPORT="2")
without = []
for _ in range(400):
    done = subprocess.run([out], env=env, capture_output=True, timeout=60)
    err = done.stderr.decode()
    if not any(int(n) for n in re.findall(r"\breassignments=(\d+)", err)):
        without.append((done.returncode, err))
print(f"{label}: {len(without)} of 400 runs needed no handoff")
for code, err in without[:3]:
    print(f"status {code}\n{err}")
