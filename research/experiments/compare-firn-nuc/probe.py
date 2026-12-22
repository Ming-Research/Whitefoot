#!/usr/bin/env python3
"""Hardware counts of the Firn server's threads on the two levels of compare-firn's depth-16 pieces (item 1747).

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


def brief(rows):
    if not rows:
        return "-"
    means = {key: sum(r[key] for r in rows) / len(rows) for key in rows[0]}
    return f"n{len(rows)} " + " ".join(
        f"{key} {means[key]:.3f}" if key in ("ghz", "srv", "llc", "br", "l2", "l1i") else f"{key} {means[key]:.0f}"
        for key in ("krps", "srv", "ghz", "clock", "cyc_u", "cyc_k", "ins_u", "ins_k", "l1i", "l2", "llc", "br"))


for test, runs in (("set", 60), ("get", 40)):
    rows = [run(test, 3000000) for _ in range(runs)]
    out(f"{test}: " + " ".join(f"{r['krps']:.0f}" for r in rows))
    lowest, highest = min(r["krps"] for r in rows), max(r["krps"] for r in rows)
    middle = (lowest + highest) / 2
    out(f"{test} low: " + brief([r for r in rows if r["krps"] < middle]))
    out(f"{test} high: " + brief([r for r in rows if r["krps"] >= middle]))
