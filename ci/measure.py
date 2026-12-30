#!/usr/bin/env -S python3 -I
# Taken from the wf-agents engine's repository (commit
# b9974d50bbe7b68e0d589bd19a60e4fc9dd87a26, `ci/measure.py`), this note added:
# the harness of the engine's convention for a project's measurements, which
# names no project. A change follows the engine's file and is made there first.
"""Times one slice of the measurement a request names, in three checkouts, and writes a row for each round, side and
piece as one CSV file: the harness of the measure workflow (`.github/workflows/measure.yml`), which every measurement a
project declares in `[ci.measure.<name>]` of its `wf-agents.toml` runs through. It names nothing of the project it
runs in.

    measure.py prepare --base DIR --twin DIR --candidate DIR --scratch DIR [--arguments TEXT] [--pieces TEXT] NAME
    measure.py time    --base DIR --twin DIR --candidate DIR --scratch DIR [--arguments TEXT] [--pieces TEXT]
                       --first N --rounds N --out FILE NAME

The three sides. `base` is a checkout of the commit the work's change began from, the reference; `twin` a second
checkout of the same commit, the control, whose ratio to the base is the run's own noise; `candidate` the checkout of
the commit measured. A measurement is the file `measure/NAME` of the candidate, run with bash in the root of each
side's checkout, so that the same script times each side. A name is letters, digits, `_` and `-`.

The slice. The engine runs a measurement in slices, each a run of the workflow, and says which rounds this one runs:
`--first`, the first round's number from 1, and `--rounds`, how many. `--pieces` names the pieces to measure, apart by
spaces, those of the measurement whose comparisons have not ended yet; with none, it measures every piece.

The phases. Before either phase, the harness runs the measurement once in the candidate with `MEASURE_PHASE=pieces`:
it writes to `MEASURE_ROWS` the name of each piece it measures for the request's text, one a line, each letters,
digits and `_-.,/:=+`. The harness measures those `--pieces` names, each of which must be among them, or all of them.
`prepare` runs the measurement once in each side, untimed, for what it must have before it times, such as a build from
nothing; the workflow runs it before it takes the machine's gate, so that the machine's other jobs do not wait for it.
A measurement with nothing to prepare returns at once. `time` runs the measurement once for each round, piece and side:
in each round, each piece in each side in an order that rotates by the round's number (base, twin, candidate; then
twin, candidate, base; and so on), so that no side always runs first, and the rotation goes on from one slice to the
next. The workflow runs it under the machine's gate.

What a measurement is given, in its environment: `MEASURE_PHASE`; `MEASURE_SIDE`, the side; `MEASURE_PIECES`, the
pieces to measure apart by spaces, in the prepare phase; `MEASURE_ROUND`, the round's number, and `MEASURE_PIECE`, the
piece, in the time phase; `MEASURE_ARGUMENTS`, the text the request gave, which the measurement reads and refuses as it
must; `MEASURE_CANDIDATE`, the candidate's root, where the measurement finds its own tools, so that every side is timed
by the same ones; `MEASURE_SCRATCH`, a directory of the side's own under `--scratch`, kept from the prepare phase to the
end of the time phase; and, in the pieces and the time phases, `MEASURE_ROWS`, the file it writes to: in the time
phase a line `metric,value` for each metric it measured of the piece.

What it writes, to `--out`: a CSV file with the columns `side,round,piece,took` and then each metric, in the order the
first run wrote them, one row for each round, piece and side. `took` is the run's seconds by the clock, which the
engine sums to know what a round costs. It works nothing out from the rows: the engine pairs the sides round by round
and judges them.

What it refuses, and then writes no file: a measurement that fails, in any phase, with the end of its output; pieces
that are not as the pieces phase must write them, and a piece `--pieces` names that the measurement does not measure; a
run whose time by the clock is not above zero, as it would be where nothing ran; a line a measurement wrote that is not
`metric,value`, names a metric twice or one of the four columns, or whose value is not a finite number; and a run that
wrote other metrics than the first run did, which would leave the rows without a value of each metric.

It exits with 0 when the slice was timed, with 1 when the measurement or what it wrote was refused, and with 2 when it
could not run, saying why.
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
COLUMNS = ("side", "round", "piece", "took")
NAME = re.compile(r"[A-Za-z0-9_-]+")
PIECE = re.compile(r"[A-Za-z0-9_\-.,/:=+]+")
# What the harness gives a measurement in its environment, in one phase or another: none of them is passed on from the
# harness's own, so that a phase is given only its own.
GIVEN = ("MEASURE_PHASE", "MEASURE_SIDE", "MEASURE_PIECES", "MEASURE_ROUND", "MEASURE_PIECE", "MEASURE_ARGUMENTS",
         "MEASURE_CANDIDATE", "MEASURE_SCRATCH", "MEASURE_ROWS")
# How much of a failed measurement's output is shown.
TAIL = 50


class Failure(Exception):
    """The harness could not run, or a measurement was refused: the message says why."""

    def __init__(self, why: str, code: int = 1):
        super().__init__(why)
        self.code = code


def order(round_: int) -> list:
    """The sides in the order they run in round `round_` (from 1): rotated by one from each round to the next."""
    shift = (round_ - 1) % len(SIDES)
    return list(SIDES[shift:] + SIDES[:shift])


def read_pieces(text: str) -> list:
    """The pieces the measurement wrote in the pieces phase, in the order written."""
    pieces = []
    for number, line in enumerate(text.splitlines(), 1):
        piece = line.strip()
        if not piece:
            continue
        if not PIECE.fullmatch(piece):
            raise Failure(f"line {number} of the pieces it wrote: {line!r} is no piece's name, which holds only "
                          "letters, digits and `_-.,/:=+`")
        if piece in pieces:
            raise Failure(f"line {number} of the pieces it wrote: the piece {piece} is written twice")
        pieces.append(piece)
    if not pieces:
        raise Failure("it wrote no piece in the pieces phase, so nothing would be measured")
    return pieces


def chosen(measured: list, named: str) -> list:
    """The pieces to measure: those `named` names, apart by spaces, each one the measurement measures; with none, all
    it measures."""
    asked = list(dict.fromkeys(named.split()))
    if not asked:
        return measured
    unknown = [piece for piece in asked if piece not in measured]
    if unknown:
        raise Failure(f"--pieces names {', '.join(unknown)}, which the measurement does not measure for this request: "
                      f"it measures {', '.join(measured)}")
    return asked


def read_rows(text: str, where: str) -> list:
    """The metrics a run wrote, as (metric, value), in the order written."""
    rows, seen = [], set()
    for number, line in enumerate(text.splitlines(), 1):
        if not line.strip():
            continue
        parts = line.split(",")
        if len(parts) != 2:
            raise Failure(f"{where}, line {number} of its rows: {line!r} is not `metric,value`")
        metric, value = parts[0].strip(), parts[1].strip()
        if not NAME.fullmatch(metric):
            raise Failure(f"{where}, line {number} of its rows: {line!r} names no metric, which holds only letters, "
                          "digits, `_` and `-`")
        if metric in COLUMNS:
            raise Failure(f"{where}, line {number} of its rows: `{metric}` is a column of the harness's own")
        if metric in seen:
            raise Failure(f"{where}, line {number} of its rows: the metric {metric} is written twice")
        try:
            number_value = float(value)
        except ValueError:
            number_value = math.nan
        if not math.isfinite(number_value):
            raise Failure(f"{where}, line {number} of its rows: {metric} is {value!r}, which is no finite number")
        seen.add(metric)
        rows.append((metric, number_value))
    return rows


def table(runs: list) -> str:
    """The CSV file of the runs, each a dict with `side`, `round`, `piece`, `took` and `rows` [(metric, value)], in the
    order they ran. Every run must have written the metrics the first wrote."""
    metrics = [metric for metric, _ in runs[0]["rows"]] if runs else []
    out = io.StringIO()
    writer = csv.writer(out, lineterminator="\n")
    writer.writerow(list(COLUMNS) + metrics)
    for run in runs:
        have = [metric for metric, _ in run["rows"]]
        if sorted(have) != sorted(metrics):
            raise Failure(f"round {run['round']}, piece {run['piece']}, {run['side']}: it wrote the metrics "
                          f"{', '.join(have) or 'none'}, and the first run wrote {', '.join(metrics) or 'none'}: a row "
                          "must hold a value of each metric")
        values = dict(run["rows"])
        writer.writerow([run["side"], run["round"], run["piece"], f"{run['took']:.6f}"]
                        + [repr(values[metric]) for metric in metrics])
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
        self.name = options.name
        if not NAME.fullmatch(self.name):
            raise Failure(f"{self.name} is not the name of a measurement: letters, digits, _ and - only", 2)
        if not (self.candidate / "measure" / self.name).is_file():
            raise Failure(f"no measurement is named {self.name}: the candidate has no file measure/{self.name}", 2)
        self.named = options.pieces or ""

    def run(self, side: str, phase: str, where: str, given: dict) -> float:
        """Runs the measurement in `side`, with `given` in its environment besides what every phase is given, and
        returns its seconds by the clock; raises `Failure` with the end of its output where it fails."""
        scratch = self.scratch / self.name / side
        scratch.mkdir(parents=True, exist_ok=True)
        env = {key: value for key, value in os.environ.items() if key not in GIVEN}
        env.update(MEASURE_PHASE=phase, MEASURE_SIDE=side, MEASURE_ARGUMENTS=self.arguments,
                   MEASURE_CANDIDATE=str(self.candidate), MEASURE_SCRATCH=str(scratch), **given)
        script = self.candidate / "measure" / self.name
        with tempfile.TemporaryFile() as output:
            started = time.monotonic()
            code = subprocess.run(["bash", str(script)], cwd=self.sides[side], env=env, stdin=subprocess.DEVNULL,
                                  stdout=output, stderr=subprocess.STDOUT).returncode
            seconds = time.monotonic() - started
            if code != 0:
                output.seek(0)
                tail = "\n".join(output.read().decode("utf-8", "replace").splitlines()[-TAIL:])
                raise Failure(f"the measurement {self.name} failed with {code} in the {side} checkout, {where}; the "
                              f"end of its output:\n{tail}")
        return seconds

    def pieces(self) -> list:
        """The pieces to measure: those the measurement measures for the request's text, as `--pieces` chooses."""
        with tempfile.TemporaryDirectory(prefix="measure-pieces-") as tmp:
            written = Path(tmp) / "pieces"
            written.touch()
            self.run("candidate", "pieces", "the pieces phase", {"MEASURE_ROWS": str(written)})
            try:
                measured = read_pieces(written.read_text(encoding="utf-8", errors="replace"))
            except Failure as why:
                raise Failure(f"{self.name}: {why}") from None
        return chosen(measured, self.named)

    def prepare(self) -> None:
        pieces = self.pieces()
        for side in SIDES:
            print(f"Preparing {self.name} in the {side} checkout, for {' '.join(pieces)}.", flush=True)
            self.run(side, "prepare", "the prepare phase", {"MEASURE_PIECES": " ".join(pieces)})

    def time(self, first: int, rounds: int) -> list:
        pieces = self.pieces()
        runs = []
        for round_ in range(first, first + rounds):
            for piece in pieces:
                for side in order(round_):
                    where = f"round {round_}, piece {piece}"
                    with tempfile.TemporaryDirectory(prefix="measure-rows-") as tmp:
                        rows_file = Path(tmp) / "rows"
                        rows_file.touch()
                        took = self.run(side, "time", where, {"MEASURE_ROUND": str(round_), "MEASURE_PIECE": piece,
                                                              "MEASURE_ROWS": str(rows_file)})
                        if not took > 0:
                            raise Failure(f"{where}, {side}: its time by the clock is {took}, not above zero: nothing "
                                          "ran")
                        written = read_rows(rows_file.read_text(encoding="utf-8", errors="replace"),
                                            f"{where}, {side}")
                    runs.append({"side": side, "round": round_, "piece": piece, "took": took, "rows": written})
                    print(f"{where}, {side}: {took:.2f} s by the clock", flush=True)
        return runs


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0], formatter_class=argparse.RawTextHelpFormatter)
    parser.add_argument("phase", choices=["prepare", "time"])
    parser.add_argument("name", help="the measurement, a file measure/NAME of the candidate")
    for side in SIDES:
        parser.add_argument(f"--{side}", required=True, help=f"the {side} checkout")
    parser.add_argument("--scratch", required=True, help="the directory each side keeps its own files under")
    parser.add_argument("--arguments", help="the text the request gave the measurement")
    parser.add_argument("--pieces", help="the pieces to measure, apart by spaces; empty for every piece")
    parser.add_argument("--first", type=int, help="the number of the slice's first round, from 1, in the time phase")
    parser.add_argument("--rounds", type=int, help="how many rounds the slice runs, in the time phase")
    parser.add_argument("--out", help="the CSV file to write, in the time phase")
    options = parser.parse_args(argv)
    try:
        harness = Harness(options)
        if options.phase == "prepare":
            harness.prepare()
            return 0
        if options.first is None or options.first < 1:
            raise Failure("--first gives no round's number of 1 or more", 2)
        if options.rounds is None or options.rounds < 1:
            raise Failure("--rounds gives no number of rounds above 0", 2)
        if not options.out:
            raise Failure("--out names no file to write what was measured to", 2)
        runs = harness.time(options.first, options.rounds)
        Path(options.out).write_text(table(runs), encoding="utf-8")
        print(f"\nWrote {len(runs)} rows, rounds {options.first} to {options.first + options.rounds - 1}, to "
              f"{options.out}.")
        return 0
    except Failure as why:
        print(f"measure.py: {why}", file=sys.stderr)
        return why.code


if __name__ == "__main__":
    sys.exit(main())
