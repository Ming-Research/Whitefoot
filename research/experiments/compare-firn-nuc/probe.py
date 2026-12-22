#!/usr/bin/env python3
"""Second readings for item 1747: what puts compare-firn's depth-16 pieces on their lower level, and which client
load keeps two server CPUs busy on the NUC.

Usage: probe.py IMAGE SCRATCH. Prints a short report to stderr. It runs inside a compare-firn request on a probe
commit, on the machine the engine has emptied.
"""
import os, subprocess, sys, threading, time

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


def clients(cpus, test, depth, count, connections, poll):
    began = time.monotonic()
    running = {}
    for cpu in cpus:
        command = ["taskset", "-c", str(cpu), "redis-benchmark", "-p", str(port), "-c", str(connections),
                   "-n", str(count // len(cpus)), "-r", "100000", "-d", "3", "-P", str(depth), "-t", test, "--csv"]
        child = subprocess.Popen(command, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        running[child.pid] = child
    done = []
    while running:
        pid, status, usage = os.wait4(-1, os.WNOHANG if poll else 0)
        if pid == 0:
            time.sleep(0.002)
        elif pid in running:
            if status:
                raise SystemExit("probe: a redis-benchmark client failed")
            running.pop(pid).returncode = 0
            done.append((time.monotonic() - began, usage.ru_utime + usage.ru_stime))
        else:
            raise SystemExit("probe: the server or a helper ended during a run")
    return time.monotonic() - began, done


def run(server_cpus, client_cpus, test, depth, requests, connections=3, poll=False, check=None):
    server = start(server_cpus)
    if check:
        check()
    subprocess.run(["taskset", "-c", str(client_cpus[0]), "redis-benchmark", "-p", str(port), "-c", "3", "-n", "300000",
                    "-r", "100000", "-d", "3", "-P", "16", "-t", "set", "--csv"], capture_output=True, check=True)
    clients(client_cpus, test, depth, requests // 5, connections, poll)
    freq = []
    timer = threading.Timer(1.0, lambda: freq.append(
        int(read(f"/sys/devices/system/cpu/cpu{server_cpus[0]}/cpufreq/scaling_cur_freq")) / 1e6))
    cpu_before, used_before = busy(), ticks(server.pid)
    timer.start()
    wall, each = clients(client_cpus, test, depth, requests, connections, poll)
    used = ticks(server.pid) - used_before
    cpu_after = busy()
    timer.cancel()
    server.kill()
    server.wait()
    return {"krps": requests / wall / 1000, "srv": used / wall / len(server_cpus), "us": used / requests * 1e6,
            "cli": max(cpu / w for w, cpu in each), "ghz": freq[0] if freq else 0,
            "busy": [(a - b) / wall for a, b in zip(cpu_after, cpu_before)]}


def mean(rows, key):
    return sum(r[key] for r in rows) / len(rows)




def script(variant):
    rows = os.path.join(sys.argv[2], "probe-rows.csv")
    env = dict(os.environ, PROBE_VARIANT=variant, MEASURE_PHASE="time", MEASURE_PIECE="set-d16-c1", MEASURE_ROWS=rows)
    path = os.path.join(os.environ["MEASURE_CANDIDATE"], "measure", "compare-firn")
    done = subprocess.run(["bash", path], env=env, capture_output=True, text=True)
    if done.returncode:
        raise SystemExit("probe: the script failed: " + done.stderr[-600:])
    values = dict(line.split(",") for line in read(rows).split())
    return float(values["rps"]) / 1000, float(values["us_per_request"])


def check():
    subprocess.run(["redis-cli", "-p", str(port)], input="SET a 1\nGET a\nINCR a\n", text=True, capture_output=True,
                   check=True)


def python(checked):
    row = run([1], [2, 6, 3, 7], "set", 16, 3000000, check=check if checked else None)
    return row["krps"], row["us"]


variants = {"bash": lambda: script("bash"), "bash-nocheck": lambda: script("bash-nocheck"),
            "bash-devnull": lambda: script("bash-devnull"), "py": lambda: python(False),
            "py-check": lambda: python(True)}
results = {name: [] for name in variants}
for round_index in range(20):
    for name, one in variants.items():
        results[name].append(one())
out("set-d16-c1, 20 interleaved runs each: krps, then mean server us/request")
for name, rows in results.items():
    out(f"{name}: " + " ".join(f"{k:.0f}" for k, _ in rows) + f" | {sum(u for _, u in rows) / len(rows):.3f}")
