#!/usr/bin/env python3
"""Tests of `measure.py`, the harness of the measure workflow: each case runs it on three checkouts made in a temporary
directory, with stand-in measurements, short bash scripts, in place of the project's. Run it with
`python3 ci/measure_test.py` from any directory.
"""

import contextlib
import csv
import importlib.util
import io
import os
import tempfile
import unittest
from pathlib import Path
from unittest import mock

SCRIPT = Path(__file__).resolve().parent / "measure.py"
spec = importlib.util.spec_from_file_location("measure", SCRIPT)
measure = importlib.util.module_from_spec(spec)
spec.loader.exec_module(measure)

# A stand-in measurement: it logs each call to `calls` in its scratch's parent, and in the time phase writes the rows
# the file `rows.<side>` beside the checkouts holds for its side, if there is one, with `PAIR` replaced by the pair.
STAND_IN = """set -euo pipefail
echo "$MEASURE_PHASE $MEASURE_SIDE ${MEASURE_PAIR:-} $(basename "$PWD") $MEASURE_ARGUMENTS" >> "$MEASURE_SCRATCH/../calls"
[ "$MEASURE_PHASE" = time ] || exit 0
rows="$MEASURE_CANDIDATE/../rows.$MEASURE_SIDE"
[ -f "$rows" ] && sed "s/PAIR/$MEASURE_PAIR/" "$rows" >> "$MEASURE_ROWS"
exit 0
"""


class Checkouts:
    """Three checkouts and a scratch directory in a temporary directory, the candidate holding `.github/measure/stand`."""

    def __init__(self, tmp: Path, script: str = STAND_IN):
        self.tmp = tmp
        for side in measure.SIDES:
            (tmp / side).mkdir()
        (tmp / "candidate/.github/measure").mkdir(parents=True)
        (tmp / "candidate/.github/measure/stand").write_text(script)
        self.out = tmp / "measurement.csv"

    def rows(self, side: str, text: str):
        (self.tmp / f"rows.{side}").write_text(text)

    def args(self, phase: str, *extra: str) -> list:
        args = [phase, "stand"]
        for side in measure.SIDES:
            args += [f"--{side}", str(self.tmp / side)]
        args += ["--scratch", str(self.tmp / "scratch"), "--arguments", "file=a tests=b"]
        if phase == "time":
            args += ["--out", str(self.out)]
        return args + list(extra)

    def calls(self) -> list:
        return (self.tmp / "scratch/stand/calls").read_text().splitlines()

    def table(self) -> list:
        return list(csv.reader(self.out.read_text().splitlines()))


def run(args: list):
    """Runs the harness, and returns its exit code and what it said on its standard error."""
    err = io.StringIO()
    with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(err):
        code = measure.main(args)
    return code, err.getvalue()


class Phases(unittest.TestCase):
    def test_the_sides_rotate_from_pair_to_pair(self):
        self.assertEqual([measure.order(p) for p in range(1, 5)], [
            ["base", "twin", "candidate"], ["twin", "candidate", "base"], ["candidate", "base", "twin"],
            ["base", "twin", "candidate"],
        ])

    def test_prepare_runs_once_in_each_side_and_times_nothing(self):
        with tempfile.TemporaryDirectory() as tmp:
            c = Checkouts(Path(tmp))
            self.assertEqual(run(c.args("prepare")), (0, ""))
            self.assertEqual(c.calls(), [
                "prepare base  base file=a tests=b", "prepare twin  twin file=a tests=b",
                "prepare candidate  candidate file=a tests=b",
            ])
            self.assertFalse(c.out.exists())

    def test_each_run_is_in_its_sides_checkout_with_its_pair_in_the_rotating_order(self):
        with tempfile.TemporaryDirectory() as tmp:
            c = Checkouts(Path(tmp))
            self.assertEqual(run(c.args("time", "--pairs", "2")), (0, ""))
            self.assertEqual(c.calls(), [
                "time base 1 base file=a tests=b", "time twin 1 twin file=a tests=b",
                "time candidate 1 candidate file=a tests=b",
                "time twin 2 twin file=a tests=b", "time candidate 2 candidate file=a tests=b",
                "time base 2 base file=a tests=b",
            ])


class Table(unittest.TestCase):
    def test_the_medians_and_their_differences_stand_first_then_every_run_with_a_reported_zero_kept(self):
        with tempfile.TemporaryDirectory() as tmp:
            c = Checkouts(Path(tmp))
            # The base takes 1.0 + the pair, the twin 1.5 + the pair, the candidate 0.5 + the pair; preparing takes
            # nothing, a true 0.
            c.rows("base", "compiling,1.PAIR\npreparing,0\n")
            c.rows("twin", "compiling,1.PAIR5\npreparing,0\n")
            c.rows("candidate", "compiling,0.PAIR\npreparing,0.0\n")
            self.assertEqual(run(c.args("time", "--pairs", "5")), (0, ""))
            rows = c.table()
        self.assertEqual(rows[0], ["measure", "side", "pair", "piece", "seconds"])
        medians = [r for r in rows[1:] if r[2] == "median"]
        self.assertEqual(rows[1:1 + len(medians)], medians, "the medians stand before every run")
        self.assertEqual([(r[1], r[3]) for r in medians], [
            (side, piece) for piece in ("wall", "compiling", "preparing")
            for side in ("base", "twin", "candidate", "twin-base", "candidate-base")
        ])
        of = {(r[1], r[3]): float(r[4]) for r in medians}
        self.assertAlmostEqual(of[("base", "compiling")], 1.3)
        self.assertAlmostEqual(of[("twin", "compiling")], 1.35)
        self.assertAlmostEqual(of[("candidate", "compiling")], 0.3)
        self.assertAlmostEqual(of[("twin-base", "compiling")], 0.05)
        self.assertAlmostEqual(of[("candidate-base", "compiling")], -1.0)
        self.assertEqual([of[(side, "preparing")] for side in ("base", "twin", "candidate")], [0.0, 0.0, 0.0])
        runs = rows[1 + len(medians):]
        self.assertEqual(len(runs), 5 * 3 * 3)
        self.assertEqual([r[3] for r in runs[:3]], ["wall", "compiling", "preparing"])
        self.assertTrue(all(float(r[4]) > 0 for r in runs if r[3] == "wall"))
        self.assertEqual(sorted({r[2] for r in runs}), ["1", "2", "3", "4", "5"])

    def test_the_median_of_an_even_count_is_the_mean_of_the_two_in_the_middle(self):
        with tempfile.TemporaryDirectory() as tmp:
            c = Checkouts(Path(tmp))
            for side in measure.SIDES:
                c.rows(side, "compiling,PAIR\n")
            self.assertEqual(run(c.args("time", "--pairs", "2")), (0, ""))
            of = {(r[1], r[3]): float(r[4]) for r in c.table()[1:] if r[2] == "median"}
        self.assertEqual(of[("base", "compiling")], 1.5)
        self.assertEqual(of[("candidate-base", "compiling")], 0.0)


class Refused(unittest.TestCase):
    def refused(self, rows: dict, script: str = STAND_IN, pairs: str = "2") -> str:
        with tempfile.TemporaryDirectory() as tmp:
            c = Checkouts(Path(tmp), script)
            for side, text in rows.items():
                c.rows(side, text)
            code, said = run(c.args("time", "--pairs", pairs))
            self.assertEqual(code, 1, said)
            self.assertFalse(c.out.exists(), "a refused run writes no file")
        return said

    def test_a_negative_reported_time_is_refused(self):
        self.assertIn("compiling is '-0.1', which is no number of seconds at or above zero",
                      self.refused({"twin": "compiling,-0.1\n"}))

    def test_a_reported_time_that_is_no_number_is_refused(self):
        for value in ("abc", "nan", "inf", ""):
            with self.subTest(value=value):
                self.assertIn("which is no number of seconds", self.refused({"base": f"compiling,{value}\n"}))

    def test_a_reported_line_that_is_not_a_piece_and_seconds_or_names_wall_or_a_piece_twice_is_refused(self):
        self.assertIn("is not `piece,seconds`", self.refused({"base": "compiling\n"}))
        self.assertIn("the piece `wall` is the harness's own timing", self.refused({"base": "wall,1\n"}))
        self.assertIn("the piece compiling is written twice", self.refused({"base": "compiling,1\ncompiling,2\n"}))

    def test_a_piece_that_one_side_reports_and_another_does_not_is_refused(self):
        said = self.refused({"base": "compiling,1\n", "twin": "compiling,1\n", "candidate": "compiling,1\nextra,1\n"})
        self.assertIn("would not be compared on the same things", said)

    def test_a_measurement_that_fails_is_refused_with_the_end_of_its_output(self):
        failing = ('if [ "$MEASURE_SIDE" = twin ] && [ "${MEASURE_PAIR:-}" = 2 ]; then echo "the build broke"; '
                   'exit 3; fi\n' + STAND_IN)
        said = self.refused({}, failing)
        self.assertIn("the measurement stand failed with 3 in the twin checkout, pair 2", said)
        self.assertIn("the build broke", said)
        with tempfile.TemporaryDirectory() as tmp:
            c = Checkouts(Path(tmp), "echo cannot prepare\nexit 4\n")
            code, said = run(c.args("prepare"))
        self.assertEqual(code, 1)
        self.assertIn("failed with 4 in the base checkout, the prepare phase", said)
        self.assertIn("cannot prepare", said)

    def test_a_run_whose_time_by_the_clock_is_not_above_zero_is_refused(self):
        with mock.patch.object(measure.time, "monotonic", return_value=7.0):
            self.assertIn("not above zero: nothing ran", self.refused({}))

    def test_a_name_that_is_not_a_measurements_or_a_measurement_the_candidate_lacks_cannot_run(self):
        with tempfile.TemporaryDirectory() as tmp:
            c = Checkouts(Path(tmp))
            args = c.args("time", "--pairs", "1")
            self.assertEqual(run([args[0], "../stand"] + args[2:])[0], 2)
            code, said = run([args[0], "missing"] + args[2:])
            self.assertEqual(code, 2)
            self.assertIn("the candidate has no file .github/measure/missing", said)
            self.assertEqual(run(c.args("time", "--pairs", "0"))[0], 2)
            self.assertFalse(c.out.exists())


if __name__ == "__main__":
    os.environ.pop("MEASURE_PAIR", None)
    unittest.main()
