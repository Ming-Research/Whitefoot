#!/usr/bin/env python3
"""Sample the memory of every `lean` process of a build (item #1737).

    proof-module-memory.py STOPFILE OUT

Every 0.2 s until STOPFILE exists, read each process named `lean` that
compiles a module. Then write to OUT each module's peak anonymous and
resident memory and its time seen, the moments with the largest sum of
anonymous memory, and the processes that ran beside the modules in WATCH.
"""
import os
import sys
import time

WATCH = ("SecondCaseProof/Parses", "FirstCaseWalk", "SyntaxProof/Select")


def sample():
    seen = {}
    for pid in filter(str.isdigit, os.listdir("/proc")):
        try:
            with open(f"/proc/{pid}/cmdline", "rb") as f:
                args = f.read().decode(errors="replace").split("\0")
            if os.path.basename(args[0]) != "lean":
                continue
            src = next((a for a in args[1:] if a.endswith(".lean")), None)
            if src is None:
                continue
            with open(f"/proc/{pid}/status") as f:
                status = dict(line.split(":", 1) for line in f)
            seen[src.split("/proof/")[-1]] = tuple(
                int(status[k].split()[0]) // 1024 for k in ("RssAnon", "VmRSS"))
        except (OSError, KeyError, IndexError):
            continue
    return seen


def main():
    stop, out = sys.argv[1], sys.argv[2]
    start = time.time()
    peak, first, last, tops, beside = {}, {}, {}, [], {}
    while not os.path.exists(stop):
        now = time.time() - start
        seen = sample()
        for name, (anon, rss) in seen.items():
            a, r = peak.get(name, (0, 0))
            peak[name] = (max(a, anon), max(r, rss))
            first.setdefault(name, now)
            last[name] = now
        total = sum(a for a, _ in seen.values())
        tops.append((total, round(now, 1), sorted(seen.items(), key=lambda kv: -kv[1][0])))
        tops = sorted(tops, key=lambda t: -t[0])[:200]
        for w in WATCH:
            mine = [n for n in seen if w in n]
            if mine and total > beside.get(w, (0,))[0]:
                beside[w] = (total, round(now, 1), sorted(seen.items(), key=lambda kv: -kv[1][0]))
        time.sleep(0.2)
    with open(out, "w") as f:
        f.write("== modules by peak anonymous MiB: anon rss first-seen seconds-seen\n")
        for name, (a, r) in sorted(peak.items(), key=lambda kv: -kv[1][0])[:40]:
            f.write(f"{a:6d} {r:6d} {first[name]:7.1f} {last[name] - first[name]:7.1f} {name}\n")
        f.write("== largest sums of anonymous MiB, one per 30 s\n")
        shown = []
        for total, at, procs in tops:
            if all(abs(at - s) > 30 for s in shown) and len(shown) < 5:
                shown.append(at)
                f.write(f"sum {total} at {at} s: {procs}\n")
        f.write("== the largest sum while each watched module ran\n")
        for w, (total, at, procs) in beside.items():
            f.write(f"{w}: sum {total} at {at} s: {procs}\n")


if __name__ == "__main__":
    main()
