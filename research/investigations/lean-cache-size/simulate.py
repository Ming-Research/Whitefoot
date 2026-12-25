#!/usr/bin/env python3
"""Replays the Lean checks of runs-*.tsv (collect.py) against rules for which
builds are kept, with GitHub's hourly eviction. usage: simulate.py RUNS
The cost of a start is the modules that changed since it, with their importers,
on main's import graph; a failed build's entry adds the modules it did not
finish, which may count some twice. Every module weighs the same."""
import csv, functools, re, subprocess, sys
from collections import defaultdict


def git(*args, text=None):
    return subprocess.run(["git", *args], input=text, capture_output=True, text=True, check=True).stdout


files = [f for f in git("ls-tree", "-r", "--name-only", "origin/main", "proof").split() if f.endswith(".lean")]
blobs = git("cat-file", "--batch", text="".join(f"origin/main:{f}\n" for f in files))
importers = defaultdict(set)
for name, body in zip(files, re.split(r"(?m)^[0-9a-f]{40} blob \d+\n", blobs)[1:]):
    for module in re.findall(r"(?m)^(?:public )?import (\S+)", body):
        importers["proof/" + module.replace(".", "/") + ".lean"].add(name)
TOTAL = len(files)


@functools.lru_cache(None)
def listing(tree):
    return frozenset(git("ls-tree", "-r", tree).splitlines())


@functools.lru_cache(None)
def rebuilt(old, new):
    queue = ["proof/" + line.split("\t")[1] for line in listing(old) ^ listing(new)]
    seen = {f for f in queue if f.endswith(".lean")}
    queue = list(seen)
    while queue:
        for up in importers[queue.pop()]:
            if up not in seen:
                seen.add(up)
                queue.append(up)
    return len(seen)


def read_history(commits):
    parents = {}
    for line in git("rev-list", "--parents", *commits).splitlines():
        first, *rest = line.split()
        parents[first] = rest
    answers = git("cat-file", "--batch-check", text="".join(c + ":proof\n" for c in parents)).splitlines()
    return parents, {c: a.split()[0] for c, a in zip(parents, answers) if not a.endswith("missing")}


@functools.lru_cache(None)
def history(commit):
    seen, queue = {commit}, [commit]
    while queue:
        for up in parents[queue.pop()]:
            if up not in seen:
                seen.add(up)
                queue.append(up)
    return frozenset(tree_of_commit[c] for c in seen if c in tree_of_commit)


def parse(key):
    found = re.match(r"(proof-lake-v2|fast-proof-v3):([0-9a-f]{40})(?:-partial-\d+)?$", key)
    return found.group(1), found.group(2)


MAIN = git("rev-parse", "origin/main").strip()

rows = [r for r in csv.DictReader(open(sys.argv[1]), delimiter="\t",
                                  fieldnames="run kind commit started completed restored kept why_not rebuild total class build_s unfinished bytes best_listed".split())]
parents, tree_of_commit = read_history([MAIN] + [r["commit"] for r in rows])
main_trees = history(MAIN)
saved_at = {r["kept"] for r in rows if r["kept"] != "-"}
first_use = {}
for r in sorted(rows, key=lambda r: r["started"]):
    if r["restored"] != "-" and r["restored"] not in saved_at:
        first_use.setdefault(r["restored"], r)


def replay(capacity, keep_passed, close, replace, keep_partial=True):
    cache = {}
    for key in first_use:
        cache[key] = {"unfinished": 0, "used": "0"}
    events = sorted([(r["started"], 0, i) for i, r in enumerate(rows)] + [(r["completed"], 1, i) for i, r in enumerate(rows)])
    hour, saves, cost, wide, added, peak_added = None, 0, 0, 0, 0, 0
    for time, what, i in events:
        r = rows[i]
        if time[:13] != hour:
            hour, peak_added = time[:13], max(peak_added, added)
            added = 0
            for key in sorted(cache, key=lambda k: cache[k]["used"])[:max(0, len(cache) - capacity)]:
                del cache[key]
        tree = tree_of_commit[r["commit"]]
        own = history(r["commit"])
        usable = [(rebuilt(parse(k)[1], tree) + e["unfinished"], k) for k, e in cache.items()
                  if parse(k)[1] in own and (r["kind"] == "f" or parse(k)[0] == "proof-lake-v2")]
        best = min(usable, default=(TOTAL, None))
        if what == 0:
            cost += best[0]
            wide += best[0] * 3 > TOTAL
            if best[1]:
                cache[best[1]]["used"] = time
            continue
        key = r["kept"]
        if key == "-":
            continue
        partial = "partial" in key
        if partial and not keep_partial:
            continue
        if parse(key)[0] == "fast-proof-v3" and not partial:
            if not keep_passed or (close is not None and best[0] <= close):
                continue
        if replace and parse(key)[0] == "fast-proof-v3":
            for old in [k for k in cache if parse(k)[0] == "fast-proof-v3" and parse(k)[1] in own
                        and parse(k)[1] not in main_trees]:
                del cache[old]
                added -= 1
        cache[key] = {"unfinished": int(r["unfinished"]) if partial and r["unfinished"] != "-" else 0, "used": time}
        saves += 1
        added += 1
    return saves, cost, wide, max(peak_added, added), len(cache) - len(first_use)


print(f"{len(rows)} checks, {TOTAL} modules, {len(first_use)} entries at the start")
print("entries passed_fast close replace | saves modules_rebuilt wide_checks most_added_in_an_hour entries_added_in_all")
for capacity in (5, 10, 15, 20, 25, 30, 10_000):
    for name, keep_passed, close, replace in (
            ("as now", True, None, False), ("replace", True, None, True),
            ("skip<=50", True, 50, False), ("skip<=300", True, 300, False),
            ("skip<=300+replace", True, 300, True), ("no passed fast", False, None, False),
            ("no passed fast+replace", False, None, True)):
        print(capacity, name, "|", *replay(capacity, keep_passed, close, replace))
for capacity in (10, 25, 10_000):
    print(capacity, "no partial+replace |", *replay(capacity, True, None, True, False))
    print(capacity, "formal only |", *replay(capacity, False, None, True, False))
