#!/usr/bin/env -S python3 -I
"""Copied from wf-agents (its `ci/measure.py` at commit 247c7f5c6c0a858bd4ee9d3c883518f1549ee833), with one change: a
measurement is a file of `.github/measure/` in the candidate, not of `measure/`. This repository keeps and changes its
copy.

Times the measurements a request names, in three checkouts, and writes what they measured as one CSV file: the
harness of the measure workflow (`.github/workflows/measure.yml`), which every measurement a project declares in
`[ci.measure.<name>]` of its `wf-agents.toml` runs through. It names nothing of the project it runs in.

    measure.py prepare --base DIR --twin DIR --candidate DIR --scratch DIR [--arguments TEXT] NAME...
    measure.py time    --base DIR --twin DIR --candidate DIR --scratch DIR [--arguments TEXT] --pairs N --out FILE NAME...

The three sides. `base` is a checkout of the commit the work's change began from; `twin` a second checkout of the same
commit, the control, whose time over the base's is the run's own noise; `candidate` the checkout of the commit measured.
A measurement is the file `.github/measure/NAME` of the candidate, run with bash in the root of each side's checkout, so that
the same script times each side. A name is letters, digits, `_` and `-`.

The two phases. `prepare` runs each measurement once in each side, untimed, with `MEASURE_PHASE=prepare`, for what it
must have before it times, such as a build from nothing; the workflow runs it before it takes the machine's gate, so
that the machine's other jobs do not wait for it. A measurement with nothing to prepare returns at once. `time` runs
each measurement in pairs: a pair is one run in each side, in an order that rotates from pair to pair (base, twin,
candidate; then twin, candidate, base; and so on), so that no side always runs first. The workflow runs it under the
machine's gate.

What a measurement is given, in its environment: `MEASURE_PHASE`; `MEASURE_SIDE`, the side; `MEASURE_PAIR`, the pair's
number from 1, in the time phase; `MEASURE_ARGUMENTS`, the text the request gave, which the measurement reads and
refuses as it must; `MEASURE_CANDIDATE`, the candidate's root, where the measurement finds its own tools, so that every
side is timed by the same ones; `MEASURE_SCRATCH`, a directory of the measurement's and the side's own under
`--scratch`, kept from the prepare phase to the end of the time phase; and, in the time phase, `MEASURE_ROWS`, a file to
which it may append what it measured itself, a line `piece,seconds` for each piece.

What it writes, to `--out`: a CSV file with the columns `measure,side,pair,piece,seconds`. The harness times each run
itself, by the clock, as the piece `wall`; the pieces a measurement wrote follow. First come the medians: for each
measurement and piece, the median of each side over the pairs (`pair` is `median`), then the difference of the twin's
median and of the candidate's median from the base's (`side` is `twin-base` and `candidate-base`): the first is the
run's noise, the second what the change did. The median of an even count is the mean of the two in the middle. Then
come the rows of every run, `pair` its number. The engine gives the file as it is and works nothing out from it, so
what a reader needs first stands first.

What it refuses, and then writes no file: a measurement that fails, in either phase, with the end of its output; a run
whose `wall` is not above zero, as it would be where nothing ran; a line a measurement wrote that is not
`piece,seconds`, names `wall`, names a piece twice, or whose seconds is not a finite number at or above zero (a piece
that took no time is a true 0 and is kept); and a run that wrote other pieces than the measurement's other runs, which
leaves the sides not compared on the same things.

It exits with 0 when every measurement was timed, with 1 when one was refused, and with 2 when it could not run, saying
why.
"""

import argparse
import csv
import io
import math
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

SIDES = ("base", "twin", "candidate")
WALL = "wall"
NAME = re.compile(r"[A-Za-z0-9_-]+")
# How much of a failed measurement's output is shown.
TAIL = 50


class Failure(Exception):
    """The harness could not run, or a measurement was refused: the message says why."""

    def __init__(self, why: str, code: int = 1):
        super().__init__(why)
        self.code = code


def read_names(text: str) -> list:
    """The measurements named, one a line or apart by white space, each once, in the order given."""
    names = []
    for name in text.split():
        if not NAME.fullmatch(name):
            raise Failure(f"{name} is not the name of a measurement: letters, digits, _ and - only", 2)
        if name not in names:
            names.append(name)
    if not names:
        raise Failure("no measurement is named", 2)
    return names


def order(pair: int) -> list:
    """The sides in the order they run in pair `pair` (from 1): rotated by one from each pair to the next."""
    shift = (pair - 1) % len(SIDES)
    return list(SIDES[shift:] + SIDES[:shift])


def read_rows(text: str, where: str) -> list:
    """The pieces a measurement wrote, as (piece, seconds), in the order written."""
    rows, seen = [], set()
    for number, line in enumerate(text.splitlines(), 1):
        if not line.strip():
            continue
        parts = line.split(",")
        if len(parts) != 2:
            raise Failure(f"{where}, line {number} of its rows: {line!r} is not `piece,seconds`")
        piece, value = parts[0].strip(), parts[1].strip()
        if not piece or '"' in piece:
            raise Failure(f"{where}, line {number} of its rows: {line!r} names no piece")
        if piece == WALL:
            raise Failure(f"{where}, line {number} of its rows: the piece `{WALL}` is the harness's own timing")
        if piece in seen:
            raise Failure(f"{where}, line {number} of its rows: the piece {piece} is written twice")
        try:
            seconds = float(value)
        except ValueError:
            seconds = math.nan
        if not math.isfinite(seconds) or seconds < 0:
            raise Failure(f"{where}, line {number} of its rows: {piece} is {value!r}, which is no number of seconds "
                          "at or above zero")
        seen.add(piece)
        rows.append((piece, seconds))
    return rows


def median(values: list) -> float:
    ordered = sorted(values)
    middle = len(ordered) // 2
    return ordered[middle] if len(ordered) % 2 else (ordered[middle - 1] + ordered[middle]) / 2


def table(runs: list) -> str:
    """The CSV file of the runs, each a dict with `measure`, `side`, `pair` and `rows` [(piece, seconds)], the `wall`
    row first: the medians and their differences first, then every run. Every run of a measurement must hold the same
    pieces."""
    out = io.StringIO()
    writer = csv.writer(out, lineterminator="\n")
    writer.writerow(["measure", "side", "pair", "piece", "seconds"])
    names = list(dict.fromkeys(run["measure"] for run in runs))
    for name in names:
        own = [run for run in runs if run["measure"] == name]
        pieces = [piece for piece, _ in own[0]["rows"]]
        for run in own:
            have = [piece for piece, _ in run["rows"]]
            if sorted(have) != sorted(pieces):
                raise Failure(f"{name}: the run of pair {run['pair']} in the {run['side']} wrote the pieces "
                              f"{', '.join(have)}, and its first run wrote {', '.join(pieces)}: the sides would not "
                              "be compared on the same things")
        for piece in pieces:
            of = {side: median([dict(run["rows"])[piece] for run in own if run["side"] == side]) for side in SIDES}
            for side in SIDES:
                writer.writerow([name, side, "median", piece, f"{of[side]:.6f}"])
            writer.writerow([name, "twin-base", "median", piece, f"{of['twin'] - of['base']:.6f}"])
            writer.writerow([name, "candidate-base", "median", piece, f"{of['candidate'] - of['base']:.6f}"])
    for run in runs:
        for piece, seconds in run["rows"]:
            writer.writerow([run["measure"], run["side"], run["pair"], piece, f"{seconds:.6f}"])
    return out.getvalue()


class Harness:
    def __init__(self, options):
        self.sides = {side: Path(getattr(options, side)).resolve() for side in SIDES}
        for side, path in self.sides.items():
            if not path.is_dir():
                raise Failure(f"the {side} checkout {path} is no directory", 2)
        self.candidate = self.sides["candidate"]
        self.scratch = Path(options.scratch).resolve()
        self.arguments = options.arguments or ""
        self.names = read_names(" ".join(options.names))
        for name in self.names:
            if not (self.candidate / ".github" / "measure" / name).is_file():
                raise Failure(f"no measurement is named {name}: the candidate has no file .github/measure/{name}", 2)

    def run(self, name: str, side: str, phase: str, pair=None, rows=None) -> float:
        """Runs the measurement `name` in `side` and returns its seconds by the clock; raises `Failure` with the end of
        its output where it fails."""
        scratch = self.scratch / name / side
        scratch.mkdir(parents=True, exist_ok=True)
        env = dict(os.environ, MEASURE_PHASE=phase, MEASURE_SIDE=side, MEASURE_ARGUMENTS=self.arguments,
                   MEASURE_CANDIDATE=str(self.candidate), MEASURE_SCRATCH=str(scratch))
        env.pop("MEASURE_PAIR", None)
        env.pop("MEASURE_ROWS", None)
        if pair is not None:
            env["MEASURE_PAIR"] = str(pair)
        if rows is not None:
            env["MEASURE_ROWS"] = str(rows)
        script = self.candidate / ".github" / "measure" / name
        with tempfile.TemporaryFile() as output:
            started = time.monotonic()
            code = subprocess.run(["bash", str(script)], cwd=self.sides[side], env=env, stdin=subprocess.DEVNULL,
                                  stdout=output, stderr=subprocess.STDOUT).returncode
            seconds = time.monotonic() - started
            if code != 0:
                output.seek(0)
                tail = "\n".join(output.read().decode("utf-8", "replace").splitlines()[-TAIL:])
                at = f"pair {pair}" if pair is not None else "the prepare phase"
                raise Failure(f"the measurement {name} failed with {code} in the {side} checkout, {at}; the end of "
                              f"its output:\n{tail}")
        return seconds

    def prepare(self) -> None:
        for name in self.names:
            for side in SIDES:
                print(f"Preparing {name} in the {side} checkout.", flush=True)
                self.run(name, side, "prepare")

    def time(self, pairs: int) -> list:
        runs = []
        for name in self.names:
            for pair in range(1, pairs + 1):
                for side in order(pair):
                    with tempfile.TemporaryDirectory(prefix="measure-rows-") as tmp:
                        rows_file = Path(tmp) / "rows"
                        rows_file.touch()
                        wall = self.run(name, side, "time", pair, rows_file)
                        where = f"{name}, pair {pair}, {side}"
                        if not wall > 0:
                            raise Failure(f"{where}: its time by the clock is {wall}, not above zero: nothing ran")
                        written = read_rows(rows_file.read_text(encoding="utf-8", errors="replace"), where)
                    runs.append({"measure": name, "side": side, "pair": pair, "rows": [(WALL, wall)] + written})
                    print(f"{where}: {wall:.2f} s by the clock", flush=True)
        return runs


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0], formatter_class=argparse.RawTextHelpFormatter)
    parser.add_argument("phase", choices=["prepare", "time"])
    parser.add_argument("names", nargs="+", help="the measurements, each a file .github/measure/NAME of the candidate")
    for side in SIDES:
        parser.add_argument(f"--{side}", required=True, help=f"the {side} checkout")
    parser.add_argument("--scratch", required=True, help="the directory each measurement keeps its own files under")
    parser.add_argument("--arguments", help="the text the request gave the measurements")
    parser.add_argument("--pairs", type=int, help="how many pairs of runs, in the time phase")
    parser.add_argument("--out", help="the CSV file to write, in the time phase")
    options = parser.parse_args(argv)
    try:
        harness = Harness(options)
        if options.phase == "prepare":
            harness.prepare()
            return 0
        if options.pairs is None or options.pairs < 1:
            raise Failure("--pairs gives no number of pairs above 0", 2)
        if not options.out:
            raise Failure("--out names no file to write what was measured to", 2)
        text = table(harness.time(options.pairs))
        Path(options.out).write_text(text, encoding="utf-8")
        print("\nThe medians, and their differences from the base's:")
        print("".join(line + "\n" for line in text.splitlines() if ",median," in line or line.startswith("measure,")),
              end="")
        return 0
    except Failure as why:
        print(f"measure.py: {why}", file=sys.stderr)
        return why.code


if __name__ == "__main__":
    sys.exit(main())
