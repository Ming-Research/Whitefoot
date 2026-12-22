#!/usr/bin/env python3
"""Readings for item 1747: the two levels of compare-firn's depth-16 pieces and the two-server-CPU placement on the NUC.

Usage: probe.py IMAGE SCRATCH. Prints a short report to stderr. It runs inside a compare-firn request on a probe
commit, on the machine the engine has emptied.
"""
import os, shutil, subprocess, sys, time

image, scratch = sys.argv[1], sys.argv[2]
HZ = os.sysconf("SC_CLK_TCK")
port = 23000 + os.getpid() % 2000


def out(line):
    print(line, file=sys.stderr, flush=True)


def read(path):
    try:
        with open(path) as handle:
            return handle.read().strip()
    except OSError:
        return "?"


def ticks(pid):
    fields = read(f"/proc/{pid}/stat").rsplit(") ", 1)[1].split()
    return (int(fields[11]) + int(fields[12])) / HZ


def start(cpus, prefix=()):
    global port
    port += 1
    env = dict(os.environ, WF_DRIVERS=str(len(cpus)))
    command = list(prefix) + ["taskset", "-c", ",".join(map(str, cpus)), image, "--port", str(port)]
    server = subprocess.Popen(command, env=env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    for _ in range(400):
        ping = subprocess.run(["redis-cli", "-p", str(port), "PING"], capture_output=True, text=True)
        if "PONG" in ping.stdout:
            return server
        time.sleep(0.05)
    raise SystemExit("probe: the server never answered")


def stop(server):
    server.kill()
    server.wait()


def clients(cpus, test, depth, count, connections=3):
    """One redis-benchmark per client CPU; returns wall seconds, each client's (wall, cpu)."""
    began = time.monotonic()
    running = {}
    for cpu in cpus:
        command = ["taskset", "-c", str(cpu), "redis-benchmark", "-p", str(port), "-c", str(connections),
                   "-n", str(count // len(cpus)), "-r", "100000", "-d", "3", "-P", str(depth), "-t", test, "--csv"]
        child = subprocess.Popen(command, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        running[child.pid] = cpu
    done = {}
    while running:
        pid, status, usage = os.wait4(-1 if False else next(iter(running)), os.WNOHANG)
        if pid == 0:
            time.sleep(0.002)
            # poll the others as well
            for other in list(running)[1:]:
                pid, status, usage = os.wait4(other, os.WNOHANG)
                if pid:
                    break
        if pid:
            if status:
                raise SystemExit("probe: a redis-benchmark client failed")
            done[running.pop(pid)] = (time.monotonic() - began, usage.ru_utime + usage.ru_stime)
    return time.monotonic() - began, [done[cpu] for cpu in cpus]


def warm(client_cpus, test, depth, requests):
    subprocess.run(["taskset", "-c", str(client_cpus[0]), "redis-benchmark", "-p", str(port), "-c", "3", "-n", "300000",
                    "-r", "100000", "-d", "3", "-P", "16", "-t", "set", "--csv"], capture_output=True, check=True)
    clients(client_cpus, test, depth, requests // 5)


def timed(server, server_cpus, client_cpus, test, depth, requests):
    before = ticks(server.pid)
    wall, each = clients(client_cpus, test, depth, requests)
    used = ticks(server.pid) - before
    return {
        "krps": requests / wall / 1000,
        "srv": used / wall / len(server_cpus),
        "srvus": used / requests * 1e6,
        "cli": [cpu / w for w, cpu in each],
        "cliwall": [w for w, _ in each],
    }


def show(label, rows):
    out(f"{label}: krps " + " ".join(f"{r['krps']:.0f}" for r in rows))
    out(f"{label}: srv_util " + " ".join(f"{r['srv']*100:.0f}" for r in rows))
    out(f"{label}: srv_us " + " ".join(f"{r['srvus']:.3f}" for r in rows))
    out(f"{label}: cli_util_max " + " ".join(f"{max(r['cli'])*100:.0f}" for r in rows))
    out(f"{label}: cli_end_spread_ms " + " ".join(f"{(max(r['cliwall'])-min(r['cliwall']))*1000:.0f}" for r in rows))


def group(label, server_cpus, client_cpus, test, depth, requests, runs, prefix=(), one_server=False):
    rows = []
    server = None
    for index in range(runs):
        if server is None or not one_server:
            if server is not None:
                stop(server)
            server = start(server_cpus, prefix)
            warm(client_cpus, test, depth, requests)
        rows.append(timed(server, server_cpus, client_cpus, test, depth, requests))
    stop(server)
    show(label, rows)


siblings = {c: read(f"/sys/devices/system/cpu/cpu{c}/topology/thread_siblings_list") for c in range(os.cpu_count())}
out("siblings " + " ".join(f"{c}:{s}" for c, s in siblings.items()))
cpufreq = "/sys/devices/system/cpu/cpu1/cpufreq/"
out(f"governor={read(cpufreq + 'scaling_governor')} driver={read(cpufreq + 'scaling_driver')} "
    f"no_turbo={read('/sys/devices/system/cpu/intel_pstate/no_turbo')} aslr={read('/proc/sys/kernel/randomize_va_space')} "
    f"thp={read('/sys/kernel/mm/transparent_hugepage/enabled')} perf_paranoid={read('/proc/sys/kernel/perf_event_paranoid')} "
    f"perf={shutil.which('perf')} setarch={shutil.which('setarch')}")

one, four = [1], [2, 6, 3, 7]
group("A fresh set-d16-c1", one, four, "set", 16, 3000000, 24)
group("B same-server set-d16-c1", one, four, "set", 16, 3000000, 12, one_server=True)
group("C noaslr set-d16-c1", one, four, "set", 16, 3000000, 24, prefix=("setarch", os.uname().machine, "-R"))
for test in ("set", "get", "mset"):
    for depth in (16, 1):
        requests = 3000000 if depth == 16 else 400000
        group(f"D2 {test}-d{depth}-c2 cli=3,7,0,4", [1, 2], [3, 7, 0, 4], test, depth, requests, 3)
