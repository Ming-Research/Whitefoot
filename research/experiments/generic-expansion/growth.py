#!/usr/bin/env python3
"""Compare the vectors one generic declaration needs with the open
applications written on the way to them.

Reads the trace #1095 retained and runs no compiler. For the symbolic
instance s of each generic declaration and each source target d it gives
V, the distinct implicit vectors at d, and W, the distinct open written
applications on paths from s to d. The research record
research/investigations/generic-expansion/LIMIT.md uses the output.
"""
import collections
import io
from pathlib import Path
import re
import tarfile
import zipfile

HERE = Path(__file__).resolve().parent
TRACE = HERE / "delivered/50612687862/measurement-details.zip"
APPENDIX = HERE.parents[2] / "spec/next/kernel-appendix.md"
PROGRAMS = ("indexed-membership", "hash-map", "firn", "halo", "window")


def prelude():
    text = APPENDIX.read_text(encoding="utf-8").split("fn shared_close")[0]
    return set(re.findall(r"^(?:opaque |nocopy |nodrop )*(?:struct|enum|fn) (\w+)", text, re.M)) | {"shared_close"}


def symbolic(text):
    edges, closed, keys, seeds, origins = set(), {}, {}, [], collections.defaultdict(set)
    for line in text.splitlines()[1:]:
        kind, phase, *row = line.split("\t")
        if phase != "symbolic":
            continue
        if kind == "edge" and row[0] != "materialize":
            edges.add((row[0], row[1], row[4], row[5]))
        elif kind == "site":
            closed[row[0]] = row[2] == "1"
        elif kind == "key":
            keys[row[0]] = row[1], row[2]
        elif kind == "seed":
            seeds.append(((row[0], row[1]), row[2]))
        elif kind == "origin":
            origins[row[0], row[1]].add(row[2])
    return edges, closed, keys, seeds, origins


def reach(edges, closed, seeds):
    after = collections.defaultdict(list)
    for relation, site, caller, target in edges:
        after[caller].append((site, target, relation != "bound" and closed[site]))
    arrivals, uses, seen, todo = collections.defaultdict(set), collections.defaultdict(set), set(), list(seeds)
    while todo:
        state = todo.pop()
        if state in seen:
            continue
        seen.add(state)
        origin, caller = state
        for site, target, fresh in after[caller]:
            if not fresh:
                arrivals[origin].add(target)
                uses[origin].add((caller, site, target))
            todo.append(((("site", site) if fresh else origin), target))
    return arrivals, uses


def measure(text, supplied):
    edges, closed, keys, seeds, recorded = symbolic(text)
    arrivals, uses = reach(edges, closed, seeds)
    if dict(arrivals) != dict(recorded):
        raise SystemExit("the walk disagrees with the recorded origins")
    for origin, found in arrivals.items():
        if origin[0] != "symbolic":
            continue
        vectors = collections.defaultdict(set)
        for key in found:
            vectors[keys[key]].add(key)
        written = {(keys[a], site, keys[b]) for a, site, b in uses[origin]}
        before = collections.defaultdict(set)
        for a, site, b in written:
            before[b].add((a, site))
        for target, vs in vectors.items():
            sites, todo, seen = set(), [target], set()
            while todo:
                at = todo.pop()
                if at in seen:
                    continue
                seen.add(at)
                sites |= {(a, site, at) for a, site in before[at]}
                todo.extend(a for a, _ in before[at])
            yield target[1] in supplied, len(vs), len(sites)


def main():
    supplied = prelude()
    print("program\ttargets\tpairs\tmax V\tmax V/W")
    with zipfile.ZipFile(TRACE) as outer:
        for program in PROGRAMS:
            name = next(n for n in outer.namelist() if n.endswith(f"expansion-workload-{program}.tar.gz"))
            with tarfile.open(fileobj=io.BytesIO(outer.read(name))) as units:
                rows = [row for unit in units if unit.isfile()
                        for row in measure(units.extractfile(unit).read().decode(), supplied)]
            for label, wanted in (("prelude", True), ("source", False)):
                part = [(v, w) for p, v, w in rows if p == wanted]
                if part:
                    print(program, label, len(part), max(v for v, _ in part),
                          f"{max(v / w for v, w in part):.2f}", sep="\t")


if __name__ == "__main__":
    main()
