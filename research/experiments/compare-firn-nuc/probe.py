#!/usr/bin/env python3
"""Whether keeping the other cores awake removes the two levels of compare-firn's depth-16 pieces (item 1747), with
the server's clock rate on each run.

Usage: probe.py IMAGE SCRATCH. Prints a short report to stderr. It runs inside a compare-firn request on a probe
commit, on the machine the engine has emptied.
"""
import ctypes, os, struct, subprocess, sys, time

image = sys.argv[1]
HZ = os.sysconf("SC_CLK_TCK")
CPUS = os.cpu_count()
port = 23000 + os.getpid() % 2000


def out(line):
    print(line, file=sys.stderr, flush=True)


def read(path):
    with open(path) as handle:
        return handle.read()


def ticks(pid):
    fields = read(f"/proc/{pid}/stat").rsplit(") ", 1)[1].split()
    return (int(fields[11]) + int(fields[12])) / HZ


def busy():
    result = []
    for line in read("/proc/stat").splitlines()[1:CPUS + 1]:
        f = [int(x) for x in line.split()[1:9]]
        result.append((sum(f) - f[3] - f[4]) / HZ)
    return result


def pinned(cpu, code):
    return subprocess.Popen(["taskset", "-c", str(cpu), "python3", "-I", "-c", code])


def start(cpus):
    global port
    port += 1
    env = dict(os.environ, WF_DRIVERS=str(len(cpus)))
    command = ["taskset", "-c", ",".join(map(str, cpus)), image, "--port", str(port)]
    server = subprocess.Popen(command, env=env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    for _ in range(400):
        if "PONG" in subprocess.run(["redis-cli", "-p", str(port), "PING"], capture_output=True, text=True).stdout:
            return server
        time.sleep(0.05)
    raise SystemExit("probe: the server never answered")


# name: (perf event type, config, exclude bit: 4 is user space, 5 the kernel)
EVENTS = {"clock": (1, 1, None), "cyc_u": (0, 0, 5), "cyc_k": (0, 0, 4), "ins_u": (0, 1, 5), "ins_k": (0, 1, 4),
          "l1i": (3, 0x10001, None), "l2": (4, 0x3F24, None), "llc": (0, 3, None), "br": (0, 5, None)}
libc = ctypes.CDLL(None, use_errno=True)


def counters(pid):
    """One counter per event and thread of the server; the threads exist once the server has answered."""
    opened = []
    for tid in os.listdir(f"/proc/{pid}/task"):
        for name, (kind, config, exclude) in EVENTS.items():
            flags = 1 << 6 | (1 << exclude if exclude else 0)
            attr = ctypes.create_string_buffer(struct.pack("IIQQQQQ", kind, 64, config, 0, 0, 3, flags), 64)
            fd = libc.syscall(298, attr, int(tid), -1, -1, 0)
            if fd < 0:
                raise SystemExit(f"probe: perf_event_open {name}: {os.strerror(ctypes.get_errno())}")
            opened.append((name, fd))
    return opened


def sample(opened):
    return [struct.unpack("QQQ", os.read(fd, 24)) for _, fd in opened]


def counted(opened, before, after):
    total = dict.fromkeys(EVENTS, 0.0)
    for (name, fd), b, a in zip(opened, before, after):
        value, enabled, running = (y - x for x, y in zip(b, a))
        if running:
            total[name] += value * enabled / running
        os.close(fd)
    return total


def clients(cpus, test, depth, count):
    running = {}
    for cpu in cpus:
        command = ["taskset", "-c", str(cpu), "redis-benchmark", "-p", str(port), "-c", "3",
                   "-n", str(count // len(cpus)), "-r", "100000", "-d", "3", "-P", str(depth), "-t", test, "--csv"]
        child = subprocess.Popen(command, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        running[child.pid] = child
    while running:
        pid, status = os.wait()
        if pid not in running or status:
            raise SystemExit("probe: a redis-benchmark client or the server failed")
        running.pop(pid).returncode = 0


def run(test, requests):
    server = start([1])
    client_cpus = [2, 6, 3, 7]
    subprocess.run(["taskset", "-c", "2", "redis-benchmark", "-p", str(port), "-c", "3", "-n", "300000",
                    "-r", "100000", "-d", "3", "-P", "16", "-t", "set", "--csv"], capture_output=True, check=True)
    clients(client_cpus, test, 16, requests // 5)
    opened = counters(server.pid)
    before, began = sample(opened), time.monotonic()
    clients(client_cpus, test, 16, requests)
    wall, after = time.monotonic() - began, sample(opened)
    total = counted(opened, before, after)
    server.kill()
    server.wait()
    row = {name: value / requests for name, value in total.items()}
    row["ghz"] = (total["cyc_u"] + total["cyc_k"]) / total["clock"]
    row["krps"] = requests / wall / 1000
    row["srv"] = total["clock"] / 1e9 / wall
    return row


def per_cpu():
    """Unhalted cycles and reference cycles of each CPU, whatever runs on it."""
    opened = []
    for cpu in range(CPUS):
        for name, config in (("cyc", 0), ("ref", 9)):
            attr = ctypes.create_string_buffer(struct.pack("IIQQQQQ", 0, 64, config, 0, 0, 3, 0), 64)
            fd = libc.syscall(298, attr, -1, cpu, -1, 0)
            if fd < 0:
                raise SystemExit(f"probe: perf_event_open on CPU {cpu}: {os.strerror(ctypes.get_errno())}")
            opened.append(fd)
    return opened


def measured(test, spinning):
    spinners = []
    if spinning:
        for cpu in (0, 4, 2, 6, 3, 7):
            spinners.append(subprocess.Popen(["chrt", "-i", "0", "taskset", "-c", str(cpu), "sh", "-c",
                                              "while :; do :; done"]))
    opened = per_cpu()
    before, began = sample([(None, fd) for fd in opened]), time.monotonic()
    row = run(test, 3000000)
    wall, after = time.monotonic() - began, sample([(None, fd) for fd in opened])
    for spinner in spinners:
        spinner.kill()
        spinner.wait()
    for fd in opened:
        os.close(fd)
    cyc_ref = [(a[0] - b[0], c[0] - d[0]) for a, b, c, d in zip(after[::2], before[::2], after[1::2], before[1::2])]
    row["awake"] = sum(ref for _, ref in cyc_ref) / (2.6e9 * wall)
    return row


def brief(rows):
    means = {key: sum(r[key] for r in rows) / len(rows) for key in rows[0]}
    return (f"krps {means['krps']:.0f} ghz {means['ghz']:.3f} clock_ns {means['clock']:.0f} "
            f"cycles {means['cyc_u'] + means['cyc_k']:.0f} awake_cpus {means['awake']:.2f}")


for test, count in (("set", 36), ("get", 20)):
    results = {False: [], True: []}
    for _ in range(count):
        for spinning in results:
            results[spinning].append(measured(test, spinning))
    for spinning, rows in results.items():
        label = f"{test} {'spin' if spinning else 'plain'}"
        out(f"{label}: " + " ".join(f"{r['krps']:.0f}" for r in rows))
        out(f"{label} ghz: " + " ".join(f"{r['ghz']:.2f}" for r in rows))
        out(f"{label} mean: " + brief(rows))
