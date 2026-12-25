"""Compare the cycle of one lot's check with and without the early proof run.

Model (seconds): a lot's check runs the gate for G and the proof workflow. Without
an early run the proof builds the lot on the newest kept build (one incremental
build c, job overhead OV) after its turn. With `ahead`, the engine asks for the
next lot's proof run when a lot gets its turn; that run starts after D and builds
on the newest kept build in its history at its start, so it rebuilds every lot
after that build; the lot's own proof run waits for its early run and then
restores the exact build (R). H is the handoff from one merge to the next turn.
The `serial` mode starts an early run only after the previous one has ended.

Usage: python3 -I ahead-lot-model.py BUILDS_TSV G R H D OV
BUILDS_TSV is lean-build-starts-2026-12-22.tsv, whose column `build_s` holds each build's
seconds and whose column `result` is `success`.
"""

import csv
import random
import sys


def successful_builds(path):
    with open(path, newline="") as handle:
        rows = csv.DictReader(handle, delimiter="\t")
        return [float(row["build_s"]) for row in rows if row["result"] == "success"]


def status_quo(lots, G, H, OV, c):
    turn, cycles = 0.0, []
    for k in range(lots):
        nxt = turn + max(G, OV + c[k]) + H
        cycles.append(nxt - turn)
        turn = nxt
    return cycles


def ahead(lots, G, R, H, D, OV, c, serial):
    turns = [0.0]
    end = {0: 0.0}
    cycles = []
    for k in range(lots):
        turn = turns[k]
        start = turn + D
        if serial:
            start = max(start, end[k])
            base = k
        else:
            base = max(j for j in range(k + 1) if end[j] <= start)
        end[k + 1] = start + OV + sum(c[base + 1:k + 2])
        check_end = max(turn + G, max(turn, end[k]) + R)
        nxt = check_end + H
        turns.append(nxt)
        cycles.append(nxt - turn)
    return cycles


def mean_after_warmup(cycles):
    kept = cycles[100:]
    return sum(kept) / len(kept)


def main():
    if len(sys.argv) != 7:
        sys.exit("usage: python3 -I ahead-lot-model.py BUILDS_TSV G R H D OV")
    path, G, R, H, D, OV = sys.argv[1], *map(float, sys.argv[2:7])
    builds = successful_builds(path)
    lots = 3000
    rng = random.Random(1)
    c = [rng.choice(builds) for _ in range(lots)]
    print(f"builds={len(builds)} G={G:.0f} R={R:.0f} H={H:.0f} D={D:.0f} OV={OV:.0f}")
    print(f"status quo cycle  {mean_after_warmup(status_quo(lots, G, H, OV, c)):.0f} s")
    print(f"ahead, as engine  {mean_after_warmup(ahead(lots, G, R, H, D, OV, c, False)):.0f} s")
    print(f"ahead, serial     {mean_after_warmup(ahead(lots, G, R, H, D, OV, c, True)):.0f} s")


if __name__ == "__main__":
    main()
