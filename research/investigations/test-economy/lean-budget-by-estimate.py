#!/usr/bin/env python3
"""Budgets of a restored Lean build that follow its estimate (item 1616).

Reads `lean-stage-readings-2026-12-20.tsv` (the build stages of 503 jobs of
2026-12-19 and 12-20; lean-stage-budgets.md, "Lean stage readings after the
model grew") and does two things.

  --samples-out FILE   write the readings the rule counts (exit 0, at least 650
                       modules, a CPU model with a column, an estimate of the
                       rebuild) as a samples file of .github/recompute-time-budgets.py,
                       which then sets the cells of a scaled row:

                         python3 lean-budget-by-estimate.py --samples-out /tmp/samples.json
                         python3 .github/recompute-time-budgets.py table \\
                             --samples /tmp/samples.json --budgets .github/time-budgets.txt [--write]

                       The cells are that tool's output; this script computes none.

  --replay [--offset S]  judge each reading by the budgets four ways would have set
                       from the other readings of its CPU model, and print the
                       share of readings over their budget when their time is
                       as measured and when it is 1.5 and 2 times slower. A way
                       that reports a reading as it is measured reports a
                       build that did not slow down. The rule is the tool's.
                       Two splits: the first half of a model's readings in time
                       sets the budget for the second ("time"), and alternate
                       readings set it for each other ("alternate").

The four ways: `seconds rows` the budgets in seconds of the two rows of
2026-12-20 (narrow and wide by the classifier with the 125 s test); `shared
scaled row` one row of seconds for an estimate of 70 s, scaled to each build's
estimate plus 30 s; `two scaled rows` the same with a row for each class;
`4 wide sizes` seconds rows by the size of the estimate (up to 125, 250, 500
and over 500 s). `--offset` replays the scaled rows with another fixed part of the
estimate than 30 s, for the comparison of 0, 15, 30, 60 and 90 s.
"""
import argparse
import csv
import importlib.util
import json
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
TSV = os.path.join(HERE, "lean-stage-readings-2026-12-20.tsv")
TOOL = os.path.join(HERE, "..", "..", "..", ".github", "recompute-time-budgets.py")
OFFSET, REFERENCE = 30, 100


def tool():
    spec = importlib.util.spec_from_file_location("recompute_time_budgets", TOOL)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def number(text):
    try:
        return float(text)
    except ValueError:
        return None


def counted():
    """The readings the rule counts, oldest first."""
    with open(TSV, newline="") as handle:
        rows = list(csv.DictReader(handle, delimiter="\t"))
    kept = [r for r in rows
            if r["exit"] == "0" and (number(r["modules"]) or 0) >= 650 and r["column"] != "-"
            and number(r["estimate_rebuild_s"])]
    kept.sort(key=lambda r: r["run_created_utc"])
    return kept


def samples(rows):
    jobs = {}
    for r in rows:
        stamp = r["run_created_utc"].replace("Z", ".0000000Z")
        budget = number(r["logged_budget_s"])
        jobs[r["job"]] = {
            "run": int(r["run"]), "branch": "main", "cpu": r["cpu_model"],
            "rows": [{"label": r["stage_label"], "cs": round(float(r["seconds"]) * 100), "exit": 0,
                      "ts": stamp, "budget": None if budget is None else int(budget), "budget_row": None,
                      "estimate": float(r["estimate_rebuild_s"])}]}
    return {"jobs": jobs}


def replay(rows, rule):
    """{(split, way, slowdown): share of the readings over their budget}."""
    def cells(fit, key, scaled):
        """Budget per key from the fit readings: a function of (estimate)."""
        groups = {}
        for r in fit:
            seconds = float(r["seconds"])
            if scaled:
                seconds = seconds * REFERENCE / (OFFSET + float(r["estimate_rebuild_s"]))
            groups.setdefault(key(r), []).append(round(seconds * 100))
        return {k: rule(v) for k, v in groups.items()}

    def size(r):
        estimate = float(r["estimate_rebuild_s"])
        return 0 if estimate <= 125 else 1 if estimate <= 250 else 2 if estimate <= 500 else 3

    ways = {
        "seconds rows": (lambda r: r["class_under_125s_rule"], False),
        "4 wide sizes": (lambda r: ("narrow",) if r["class_under_125s_rule"] == "narrow" else (size(r),), False),
        "shared scaled row": (lambda r: 0, True),
        "two scaled rows": (lambda r: r["class_under_125s_rule"], True),
    }
    over = {}
    total = {}
    for column in sorted({r["column"] for r in rows}):
        mine = [r for r in rows if r["column"] == column]
        half = len(mine) // 2
        splits = {"time": (mine[:half], mine[half:]), "alternate": (mine[0::2], mine[1::2])}
        for split, (fit, test) in splits.items():
            for way, (key, scaled) in ways.items():
                budgets = cells(fit, key, scaled)
                fallback = max(budgets.values())
                for r in test:
                    cell = budgets.get(key(r), fallback)
                    estimate = float(r["estimate_rebuild_s"])
                    limit = cell * (OFFSET + estimate) / REFERENCE if scaled else cell
                    for slowdown in (1.0, 1.5, 2.0):
                        k = (split, way, slowdown)
                        over[k] = over.get(k, 0) + (slowdown * float(r["seconds"]) > limit)
                        total[k] = total.get(k, 0) + 1
    return {k: over[k] / total[k] for k in over}, total


def main():
    global OFFSET
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--samples-out")
    parser.add_argument("--replay", action="store_true")
    parser.add_argument("--offset", type=int, default=OFFSET, help="seconds added to the estimate (default 30)")
    args = parser.parse_args()
    OFFSET = args.offset
    rows = counted()
    if args.samples_out:
        with open(args.samples_out, "w") as handle:
            json.dump(samples(rows), handle)
        print(f"{len(rows)} readings written to {args.samples_out}", file=sys.stderr)
    if args.replay:
        recompute = tool()
        shares, total = replay(rows, recompute.spread_rule)
        print("| split | way | readings | as measured | 1.5 times slower | 2 times slower |")
        print("| --- | --- | ---: | ---: | ---: | ---: |")
        for split in ("time", "alternate"):
            for way in ("seconds rows", "4 wide sizes", "shared scaled row", "two scaled rows"):
                cells = " | ".join(f"{100 * shares[(split, way, s)]:.0f}%" for s in (1.0, 1.5, 2.0))
                print(f"| {split} | {way} | {total[(split, way, 1.0)]} | {cells} |")
    if not args.samples_out and not args.replay:
        parser.error("name --samples-out or --replay")


if __name__ == "__main__":
    main()
