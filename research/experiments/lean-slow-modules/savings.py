"""Estimates what the changes of `timings.tsv` would have saved in the runs of
`runs.tsv`, from the modules each rebuilt (`rebuilt.tsv`).

savings.py DIR
"""
import collections, statistics, sys

def rows(name):
    with open(f"{sys.argv[1]}/{name}") as f:
        return [line.split("\t") for line in f.read().splitlines()[1:]]

cost = collections.defaultdict(float)
for module, side, lean, native, _ in rows("timings.tsv"):
    # A module measured and found not to move has no share in the estimate.
    if side.startswith("unmoved"):
        continue
    # A new module's time counts against the module it was split from.
    module = module.removesuffix("Forms")
    cost[module, side] += float(lean) + float(native)

rebuilt = collections.defaultdict(dict)
for run, module, seconds in rows("rebuilt.tsv"):
    rebuilt[module][run] = float(seconds)

saved = collections.defaultdict(float)
for module, runs in rebuilt.items():
    if (module, "before") not in cost:
        continue
    gain = statistics.median(runs.values()) * (1 - cost[module, "after"] / cost[module, "before"])
    print(f"{module}: rebuilt in {len(runs)} runs, {gain:.1f} module seconds a rebuild")
    for run in runs:
        saved[run] += gain

built = [r[0] for r in rows("runs.tsv") if int(r[4]) > 0]
mean = sum(saved[run] for run in built) / len(built)
print(f"{len(built)} runs built: mean {mean:.0f} module seconds, {mean / 4:.0f} s of four processors")
