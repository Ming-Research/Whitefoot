"""Time how long a scope still reads as populated after its process exits.

usage: python3 -I -B probe.py SECONDS  (Linux, systemd user manager)
"""
import collections, errno, os, select, subprocess, sys, tempfile, time, uuid

PAYLOAD = "import sys;open(sys.argv[1]).read(1)"
CGROUP = "/sys/fs/cgroup"


def inspect(path, name):
    """Mirror ci/measure-lock.py scope_drain_evidence; return an outcome label."""
    parent_fd = os.open(path, os.O_RDONLY | os.O_DIRECTORY)
    try:
        try:
            scope_fd = os.open(name, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW, dir_fd=parent_fd)
        except OSError as e:
            return f"open-scope-{errno.errorcode[e.errno]}"
        try:
            try:
                fd = os.open("cgroup.events", os.O_RDONLY | os.O_NOFOLLOW, dir_fd=scope_fd)
                with os.fdopen(fd) as f:
                    text = f.read()
            except OSError as e:
                try:
                    os.stat(name, dir_fd=parent_fd, follow_symlinks=False)
                    return f"read-{errno.errorcode[e.errno]}-scope-still-listed"
                except FileNotFoundError:
                    return f"read-{errno.errorcode[e.errno]}-scope-absent"
            return "populated-1" if "populated 1" in text else "populated-0"
        finally:
            os.close(scope_fd)
    finally:
        os.close(parent_fd)


def one(mode, d):
    fifo = os.path.join(d, uuid.uuid4().hex)
    os.mkfifo(fifo)
    unit = f"probe-{uuid.uuid4().hex}.scope"
    cmd = ["systemd-run", "--user", "--scope", "--quiet", "--collect", "--property=Delegate=no",
           f"--unit={unit}", "--", "python3", "-c", PAYLOAD, fifo]
    proc = subprocess.Popen(cmd)
    pid = proc.pid
    where = None
    for _ in range(1000):
        try:
            for line in open(f"/proc/{pid}/cgroup"):
                if line.startswith("0::") and unit in line:
                    where = line[3:].strip()
        except FileNotFoundError:
            pass
        if where:
            break
        time.sleep(0.002)
    parent = CGROUP + os.path.dirname(where)
    fd = os.pidfd_open(pid)
    w = os.open(fifo, os.O_WRONLY)
    os.write(w, b"x")
    os.close(w)
    select.select([fd], [], [], 10)
    os.close(fd)
    if mode == "after-wait":
        proc.wait()
    first = inspect(parent, unit)
    if mode == "after-pidfd":
        proc.wait()
    # a bounded follow-up shows what the first outcome becomes
    t0 = time.monotonic()
    last = first
    while last in ("populated-1",) or "still-listed" in last:
        if time.monotonic() - t0 > 3:
            break
        time.sleep(0.001)
        last = inspect(parent, unit)
    return first, last, time.monotonic() - t0


def run(mode, seconds, d):
    seen = collections.Counter()
    worst = {}
    end = time.monotonic() + seconds
    n = 0
    while time.monotonic() < end:
        n += 1
        first, last, dt = one(mode, d)
        seen[(first, last)] += 1
        if first != last and dt > worst.get(first, 0):
            worst[first] = dt
    print(f"{mode}: n={n}", flush=True)
    for key, count in sorted(seen.items()):
        print(f"   first={key[0]} then={key[1]} x{count}", flush=True)
    for key, dt in worst.items():
        print(f"   longest wait for {key}: {dt*1000:.1f} ms", flush=True)


with tempfile.TemporaryDirectory() as d:
    seconds = int(sys.argv[1])
    for load in (0, 4):
        ps = [subprocess.Popen([sys.executable, "-c", "while True: pass"]) for _ in range(load)]
        print(f"--- load={load}", flush=True)
        try:
            run("after-pidfd", seconds, d)
            run("after-wait", seconds, d)
        finally:
            for p in ps:
                p.kill()
