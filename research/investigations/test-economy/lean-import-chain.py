#!/usr/bin/env python3
"""The longest import chain of the Lean model and the reach of its modules.

Usage: lean-import-chain.py PROOF TIMES[,TIMES...] [MODULE...]

PROOF is a checkout's `proof/`. A line of TIMES is `MILLISECONDS... PATH`: a
`whitefoot-times` file, as `.github/proof-sources.pl record` writes, or the times
of several builds side by side, of which the shortest counts, since other work on
the machine only lengthens a time. Where several files name a module, the last
counts. A module weighs its time, at least 1 s, or the median where TIMES has
none, as in that script. A chain's length is the sum over its modules. A MODULE's
reach is the modules that import it, directly or not, with itself, and their seconds.
lean-import-chains.md beside this file records what it printed.
"""
from pathlib import Path
import re
import statistics
import sys

IMPORT = re.compile(r"^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)", re.M)


def imports(root):
    paths = [p for p in root.rglob("*.lean") if ".lake" not in p.parts and p.name != "lakefile.lean"]
    names = {".".join(p.relative_to(root).with_suffix("").parts): p for p in paths}
    return {name: {i for i in IMPORT.findall(p.read_text()) if i in names} for name, p in names.items()}


def weights(names, times):
    known = {}
    for file in times.split(","):
        for line in Path(file).read_text().splitlines():
            *millis, path = line.split(" ")
            name = path.removesuffix(".lean").replace("/", ".")
            if name in names:
                known[name] = min(map(int, millis))
    middle = statistics.median(known.values())
    return {n: max(1.0, known.get(n, middle) / 1000) for n in names}, len(known)


def chains(graph, weight):
    """The seconds of the heaviest chain that ends in each module, and its last import."""
    length, before = {}, {}
    order, seen = [], set()
    for start in graph:
        stack = [(start, False)]
        while stack:
            name, done = stack.pop()
            if done:
                order.append(name)
            elif name not in seen:
                seen.add(name)
                stack.append((name, True))
                stack.extend((i, False) for i in graph[name] if i not in seen)
    for name in order:
        before[name] = max(sorted(graph[name]), key=lambda i: length[i], default=None)
        length[name] = weight[name] + (length[before[name]] if before[name] else 0)
    return length, before


def reach(graph, names):
    importers = {}
    for name, needed in graph.items():
        for i in needed:
            importers.setdefault(i, []).append(name)
    found, queue = set(names), list(names)
    while queue:
        for name in importers.get(queue.pop(), []):
            if name not in found:
                found.add(name)
                queue.append(name)
    return found


def main():
    graph = imports(Path(sys.argv[1]))
    weight, known = weights(graph, sys.argv[2])
    length, before = chains(graph, weight)
    print(f"{len(graph)} modules, {known} timed, {sum(weight.values()):.0f} s in all")
    name = max(length, key=length.get)
    print(f"longest chain {length[name]:.1f} s")
    while name:
        print(f"  {length[name]:8.1f} {weight[name]:7.1f}  {name}")
        name = before[name]
    for name in sys.argv[3:]:
        found = reach(graph, [name])
        print(f"reach {name}: {len(found)} modules, {sum(weight[n] for n in found):.0f} s")


if __name__ == "__main__":
    main()
