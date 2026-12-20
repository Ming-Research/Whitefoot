import os, signal, subprocess, sys, time, uuid, select, tempfile, statistics, threading

PAYLOAD = "import os,sys;open(sys.argv[1]).read(1)"

def burn():
    while True:
        pass

def events(pid):
    for line in open(f"/proc/{pid}/cgroup"):
        if line.startswith("0::"):
            return "/sys/fs/cgroup" + line[3:].strip() + "/cgroup.events"

def populated(path):
    try:
        with open(path) as f:
            return "populated 1" in f.read()
    except OSError as e:
        return f"err{e.errno}"

def one(orphan, d):
    fifo = os.path.join(d, uuid.uuid4().hex)
    os.mkfifo(fifo)
    unit = f"probe-{uuid.uuid4().hex}.scope"
    cmd = ["systemd-run", "--user", "--scope", "--quiet", "--collect", "--property=Delegate=no",
           f"--unit={unit}", "--", "python3", "-c", PAYLOAD, fifo]
    if orphan:
        out = subprocess.run(["sh", "-c", 'set -m; "$@" & echo $!', "sh", *cmd],
                             capture_output=True, text=True).stdout
        pid = int(out.split()[-1]); proc = None
    else:
        proc = subprocess.Popen(cmd); pid = proc.pid
    path = None
    for _ in range(500):
        try:
            path = events(pid)
            if path and unit in path and os.path.exists(path):
                break
        except FileNotFoundError:
            pass
        time.sleep(0.005)
    fd = os.pidfd_open(pid)
    w = os.open(fifo, os.O_WRONLY); os.write(w, b"x"); os.close(w)
    select.select([fd], [], [], 10)
    t0 = time.monotonic()
    polls = 0
    first = populated(path)
    state = None
    if first is True:
        try: state = open(f"/proc/{pid}/stat").read().rsplit(") ", 1)[-1].split()[0]
        except OSError: state = "gone"
    while True:
        polls += 1
        v = populated(path)
        if v is not True:
            break
        if time.monotonic() - t0 > 5:
            v = "timeout"; break
    dt = time.monotonic() - t0
    if proc: proc.wait()
    os.close(fd)
    return first, state, dt, polls, v

def run(label, orphan, n, d):
    res = [one(orphan, d) for _ in range(n)]
    stale = [r for r in res if r[0] is True]
    dts = sorted(r[2] for r in res)
    print(f"{label}: n={n} first-read-still-populated={len(stale)} "
          f"p50={dts[n//2]*1000:.2f}ms p99={dts[int(n*.99)]*1000:.2f}ms max={dts[-1]*1000:.2f}ms "
          f"over5ms={sum(x>.005 for x in dts)} over50ms={sum(x>.05 for x in dts)}", flush=True)
    for r in sorted(stale, key=lambda r: -r[2])[:5]:
        print("   stale", r, flush=True)
    print("   final values:", {str(r[4]) for r in res}, flush=True)

with tempfile.TemporaryDirectory() as d:
    for load in (0, 4):
        ps = [subprocess.Popen([sys.executable, "-c", "while True: pass"]) for _ in range(load)]
        try:
            run(f"parent-unreaped load={load}", False, 200, d)
            run(f"orphan load={load}", True, 200, d)
        finally:
            for p in ps: p.kill()
