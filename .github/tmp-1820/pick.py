"""Temporary (#1820): the modules the trial edits, from the kept times."""
import collections, pathlib, re, sys
root = pathlib.Path("proof")
times = {p: int(m) / 1000 for m, p in (l.rstrip("\n").split(" ", 1) for l in open(root / "whitefoot-times"))}
imports = {}
for path in root.rglob("*.lean"):
    if ".lake" in path.parts or path.name == "lakefile.lean":
        continue
    found = re.findall(r"^(?:public |meta )*import (?:all )?(\S+)", path.read_text(), re.M)
    imports[str(path.relative_to(root))] = {f.replace(".", "/") + ".lean" for f in found}
importers = collections.defaultdict(set)
for name, found in imports.items():
    for f in found:
        importers[f].add(name)
def closure(name):
    seen, queue = {name}, [name]
    while queue:
        for i in importers[queue.pop()]:
            if i not in seen:
                seen.add(i); queue.append(i)
    return seen
cost = lambda s: sum(max(1, times.get(n, 1)) for n in s)
sets = {n: closure(n) for n in imports if "/" in n}
wide = min((n for n in sets if cost(sets[n]) > 650), key=lambda n: (cost(sets[n]), n))
wrong = max((n for n in sets[wide] if n in sets and n != wide and 3 <= len(sets[n]) <= 8 and cost(sets[n]) < 60), key=lambda n: (len(sets[n]), n))
small = max((n for n in sets if n not in sets[wide] and wide not in sets[n] and 3 <= len(sets[n]) <= 8 and cost(sets[n]) < 60), key=lambda n: (len(sets[n]), n))
for label, n in (("small", small), ("wide", wide), ("wrong", wrong)):
    print(f"{label}={n}")
    print(f"{label}: {n}: {len(sets[n])} modules, {cost(sets[n]):.0f} s", file=sys.stderr)
