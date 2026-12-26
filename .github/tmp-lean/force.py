"""Elaborates every module of PLAN in import order, going on past errors."""
import os, re, subprocess, sys, threading, time
from concurrent.futures import ThreadPoolExecutor, FIRST_COMPLETED, wait
plan, exe = sys.argv[1], sys.argv[2:]
picked = {}
slow = set()
for line in open(plan):
    ms, path = line.rstrip("\n").split(" ", 1)
    if path.startswith("Whitefoot/") or path == "Whitefoot.lean" or (path.startswith("Fixtures/") and int(ms) < 90000):
        picked[path] = int(ms)
    else: slow.add(path[:-5].replace('/', '.'))
def module(path): return path[:-5].replace("/", ".")
paths = {module(p): p for p in picked}
deps = {}
for m, p in paths.items():
    text = open(p, encoding="utf8").read()
    deps[m] = {i for i in re.findall(r"^import (\S+)", text, re.M) if i in paths or i in slow}
def olean(m): return ".lake/build/lib/lean/" + m.replace(".", "/") + ".olean"
for m in paths:
    if os.path.exists(olean(m)): os.remove(olean(m))
lost = set(slow)
def run(m):
    if deps[m] & lost: return m, "SKIPPED: " + " ".join(sorted(deps[m] & lost)), False
    os.makedirs(os.path.dirname(olean(m)), exist_ok=True)
    try:
        r = subprocess.run(exe + [m, paths[m], olean(m)], capture_output=True, text=True, timeout=400)
        out = (r.stdout + r.stderr).strip()
        return m, out, os.path.exists(olean(m)) and r.returncode == 0
    except subprocess.TimeoutExpired:
        return m, "TIMEOUT", False
left = dict(deps); done = set(slow); running = set(); bad = 0
start = time.time()
with ThreadPoolExecutor(4) as pool:
    while left or running:
        for m in [m for m, d in left.items() if d <= done]:
            del left[m]; running.add(pool.submit(run, m))
        ready, running = wait(running, return_when=FIRST_COMPLETED)
        for f in ready:
            m, out, ok = f.result(); done.add(m)
            if not ok: lost.add(m)
            if out or not ok:
                bad += 1
                print(f"=== {paths[m]} ok={ok}\n{out[:12000]}", flush=True)
print(f"{len(done)} modules, {bad} with messages, {time.time()-start:.0f} s")
sys.exit(1 if bad else 0)
