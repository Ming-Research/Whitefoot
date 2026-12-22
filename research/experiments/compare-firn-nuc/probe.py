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


def switches(pid):
    total = [0, 0]
    for task in os.listdir(f"/proc/{pid}/task"):
        for line in read(f"/proc/{pid}/task/{task}/status").splitlines():
            if line.startswith("voluntary_ctxt_switches"):
                total[0] += int(line.split()[1])
            elif line.startswith("nonvoluntary_ctxt_switches"):
                total[1] += int(line.split()[1])
    return total


def clients(cpus, test, depth, count, connections):
    began = time.monotonic()
    running = {}
    for cpu in cpus:
        command = ["taskset", "-c", str(cpu), "redis-benchmark", "-p", str(port), "-c", str(connections),
                   "-n", str(count // len(cpus)), "-r", "100000", "-d", "3", "-P", str(depth), "-t", test, "--csv"]
        child = subprocess.Popen(command, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        running[child.pid] = child
    done = []
    while running:
        pid, status, usage = os.wait4(-1, 0)
        if pid not in running or status:
            raise SystemExit("probe: a redis-benchmark client or the server failed")
        running.pop(pid).returncode = 0
        done.append((time.monotonic() - began, usage))
    return time.monotonic() - began, done


def run(server_cpus, client_cpus, test, depth, requests, connections):
    server = start(server_cpus)
    subprocess.run(["taskset", "-c", str(client_cpus[0]), "redis-benchmark", "-p", str(port), "-c", "3", "-n", "300000",
                    "-r", "100000", "-d", "3", "-P", "16", "-t", "set", "--csv"], capture_output=True, check=True)
    clients(client_cpus, test, depth, requests // 5, connections)
    used_before, switched = ticks(server.pid), switches(server.pid)
    wall, each = clients(client_cpus, test, depth, requests, connections)
    used = ticks(server.pid) - used_before
    switched = [b - a for a, b in zip(switched, switches(server.pid))]
    server.kill()
    server.wait()
    return {"krps": requests / wall / 1000, "srv": used / wall / len(server_cpus), "us": used / requests * 1e6,
            "cli": max((u.ru_utime + u.ru_stime) / w for w, u in each),
            "cus": sum(u.ru_utime + u.ru_stime for _, u in each) / requests * 1e6,
            "cvs": sum(u.ru_nvcsw for _, u in each) / requests * 1000,
            "civ": sum(u.ru_nivcsw for _, u in each) / requests * 1000,
            "svs": switched[0] / requests * 1000, "siv": switched[1] / requests * 1000}


def mean(rows, key):
    return sum(r[key] for r in rows) / len(rows)




def brief(rows):
    if not rows:
        return "-"
    return (f"n{len(rows)} krps {mean(rows, 'krps'):.0f} srv {100 * mean(rows, 'srv'):.0f}% us {mean(rows, 'us'):.3f} "
            f"cli {100 * mean(rows, 'cli'):.0f}% cus {mean(rows, 'cus'):.3f} cvs {mean(rows, 'cvs'):.2f} "
            f"civ {mean(rows, 'civ'):.3f} svs {mean(rows, 'svs'):.3f} siv {mean(rows, 'siv'):.3f}")


def report(label, rows):
    out(f"{label}: " + " ".join(f"{r['krps']:.0f}" for r in rows))
    middle = (min(r["krps"] for r in rows) + max(r["krps"] for r in rows)) / 2
    out(f"{label} low: " + brief([r for r in rows if r["krps"] < middle]))
    out(f"{label} high: " + brief([r for r in rows if r["krps"] >= middle]))


def series(test, depth, server_cpus, client_cpus, connection_counts, runs, requests):
    results = {c: [] for c in connection_counts}
    for _ in range(runs):
        for c in connection_counts:
            results[c].append(run(server_cpus, client_cpus, test, depth, requests, c))
    for c, rows in results.items():
        report(f"{test}-d{depth}-c{len(server_cpus)} conns{c}", rows)


one, four = [1], [2, 6, 3, 7]
series("set", 16, one, four, (3, 16, 50), 24, 3000000)
series("get", 16, one, four, (3, 50), 14, 3000000)
series("mset", 16, one, four, (3, 50), 8, 3000000)
series("set", 1, one, four, (3, 50), 4, 400000)
series("get", 1, one, four, (3, 50), 4, 400000)
