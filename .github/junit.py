#!/usr/bin/env python3
"""Write the JUnit XML that the wf-agents engine reads from a run it asked for.

The engine (wf-agents.toml at the root) runs the fast workflow and the full
workflows by hand and reads what each test became from JUnit XML files in the
artifact `test-results`, never from a log. The compiler's tests run under
libtest, as `cargo test` runs them in the gate, and stable libtest writes no
JUnit; this script reads what libtest and cargo print and writes it.

  junit.py job --job NAME --out FILE [--log FILE]... [--stamped]
               [--tests-step NAME] [--step OUTCOME NAME]...
               [--named FILE] [--skipped FILE] [--refused FILE] [--listed FILE] [--cases-log FILE]
               [--budget-out SECONDS]

    The results of one job. Each Rust test a log reports is a testcase named
    as libtest names it (`programs::wfgrep::wfgrep_searches_a_real_tree_and_agrees_with_grep`),
    in a testsuite named for its test binary as cargo describes it
    (`tests/corpus.rs`); a failed test holds what libtest printed for it.
    Where libtest ran with `--report-time` its result line ends in the
    test's seconds (`test a::b ... ok <1.234s>`), which the testcase's `time`
    holds; a log without them gives no time. A
    test binary that cargo built (`Executable`) but never ran, or that ended
    before libtest printed its result line, is a testsuite with no testcase
    and an error, which the engine reads as a unit not built. Each step given
    with `--step` that did not pass is said as a testsuite of the job's name
    with an error naming the step, except the step `--tests-step` where failed
    tests explain its failure: then the engine may run those tests again by
    name. `--stamped` reads logs whose lines begin with a time and a space,
    as gate.yml writes its stage log. Where every step that did not pass
    ended `failure` and the logs show that a compiler or Lean rejected the
    code (`junit.py recurs` below), that error carries `type="recurs"`: the
    engine then fails the commit without running it again.

    The fast workflow also gives the names it was asked for, one a line
    (`--named`), the names it skipped with the reason, a name and the reason
    apart by a tab a line (`--skipped`; each is a skipped testcase of its name
    that says the reason: a whole walk, or a test the fast check does not
    run, with the part to name instead where the list gives one), the names it
    refused with the reason,
    apart the same way (`--refused`; each is a failed testcase of its name
    that says the reason, for a name the commit cannot read), what libtest
    listed of them in each binary before the run
    (`--listed`, a log of `cargo test -- --list`), and the log of its run of
    named conformance cases (`--cases-log`). That run is the corpus test
    walking only the cases named, and the ledger test judging only the
    entries named; each case is a testcase named `conformance/<id>`, and each
    entry one named `ledger/<id>`, from the lines the adapter prints for it
    (compiler/tests/conformance/adapter.rs and adapter/ledger.rs), and the
    corpus test's own and the ledger test's own result there is not one.
    The adapter ends the result line of a case or entry that did its work
    with the seconds the work took, as libtest does
    (`test conformance/<id> ... ok <0.842s>`), which the testcase's `time`
    holds; one that did none (an entry with no target), one with no such id,
    one refused, one stopped for time and one not started has no time, never
    zero.
    `--budget-out SECONDS` says the run's time for its tests, that many seconds, was used up and the test running then was
    stopped. Each named test that was running then, its binary stopped
    before it gave a result, is a testcase with an error whose message
    begins `stopped: the fast check's time ran out`, and each named test
    that had not started is a skipped testcase whose message begins
    `not run: the fast check's time was used up`, as the engine reads them;
    the binaries the stop ended or kept from running are then not said to
    be not built.

  junit.py stages --command NAME --job JOB --unit UNIT --out-dir DIR --record FILE... [--require-records] [--when-supported]

    The seconds each stage of one job took and the budget it was held to, as the
    two files the engine reads from the artifact: `<JOB>/<NAME>.seconds.csv`
    with the columns `command,step,unit,seconds`, a row for each stage that
    ended, and `<JOB>/<NAME>.budgets.csv` with `command,step,unit,budget`, a
    row for each stage that had a budget (the last when a label ran twice, so
    that no key is given two budgets: the engine refuses the whole artifact
    then). `command` is NAME, the workflow, `step` the stage's label and
    `unit` UNIT, which distinguishes jobs with different budgets. The engine
    displays JOB, the GitHub job name, from the directory. Each FILE is a record of overruns
    (WHITEFOOT_TIME_BUDGET_RECORD of .github/run-check.pl); the stages are
    read from `FILE.stages`, which run-check.pl writes one line a stage in:
    label, seconds and budget in seconds, apart by tabs. After a successful
    job, --require-records requires a nonempty stage file with budgets for
    every FILE. After a failed job, the available stage data is still written.
    A record with no stage file gives no row, and no budget row means no
    budgets file.

    --when-supported is for a job that checks a commit older than this script:
    when no FILE has a stage file or a pending write, and the `.github/run-check.pl`
    of the working directory does not record stages, nothing is written and
    the command succeeds; otherwise it appends `recorded=true` to the file
    named by GITHUB_OUTPUT before it reads the records, so that a job's later
    step holds its stages to their budgets exactly when the stages were
    recorded.

    A GitHub-hosted job with stage rows also writes `<JOB>/machine.csv` with
    `cpu,architecture,vcpus,image,version` and one row for its runner. A
    failure to record the machine is reported without affecting the timings.

  junit.py recurs [--stamped] --log FILE...

    Prints `recurs=true` when the logs show that a compiler or Lean rejected
    the code, which fails again on a second run: a rustc or Clippy error with
    a source location and cargo's `could not compile`, a C compiler's
    `file:line:col: error:`, or Lake's error at a line of a `.lean` file, or
    under `--wfail` its warning there with `Some required targets logged
    failures`. It prints nothing where the logs also show a stopped stage, a
    killed process, a memory limit, a full disk, a failed link or a failed
    download, since a second run may pass those. A full workflow's job gives
    the line to the job that writes its results.

  junit.py lean-part --job NAME --proof DIR --out FILE --log FILE...

    The result of one machine's part of a divided Lean build (proof.yml).
    Where the logs show that Lean rejected the code, as `recurs` reads them, it
    writes one testsuite with no testcase and an error of `type="recurs"` for
    each error or warning Lake put at a line and column of a `.lean` file,
    named by the job and that place, its first line the place, the declaration
    of DIR's file it falls in and Lean's message, and prints `rejected=true`.
    Otherwise it writes a file with no testsuite and prints nothing.

  junit.py --self-test

    The script's own tests.
"""

import argparse
import csv
import io
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
import xml.etree.ElementTree as ET
from contextlib import redirect_stderr
from unittest.mock import patch
from xml.sax.saxutils import escape, quoteattr

# The most characters kept of what one failed test printed: its end, where
# libtest puts the panic message.
KEPT = 65536

COLOUR = re.compile(r"\x1b\[[0-9;]*[A-Za-z]")
# Characters XML 1.0 cannot hold.
NOT_XML = re.compile("[^\x09\x0a\x0d\x20-퟿-�\U00010000-\U0010ffff]")
# Cargo's lines for a test binary it built and one it runs, each with the
# binary's path under the target directory's `deps/` or, in Cargo's
# build-directory layout, its `build/<package>/<hash>/out/`.
BINARY_PATH = r"[^()]*(?:deps|build[/\\][^()/\\]+[/\\][^()/\\]+[/\\]out)[/\\][^()]*"
RUNNING = re.compile(r"^\s+Running (\S.*) \((" + BINARY_PATH + r")\)$")
EXECUTABLE = re.compile(r"^\s+Executable (\S.*) \((" + BINARY_PATH + r")\)$")
RESULT = re.compile(r"(?:^|\s)test (\S+)(?: - should panic)? \.\.\. (ok|FAILED|ignored(?:, .*)?)$")
# The seconds `--report-time` ends a result line with, taken off before RESULT
# reads the line, so that a log with them and a log without read the same.
TIME = re.compile(r" <(\d+(?:\.\d+)?)s>$")
OUTPUT = re.compile(r"^---- (\S+)(?: - should panic)? stdout ----$")
LISTED = re.compile(r"^    (\S+)(?: - should panic)?$")
SUMMARY = re.compile(r"^test result: (ok|FAILED)\.")
COMPILE_ERROR = re.compile(r"^error(\[E\d+\])?: (?!test failed|\d+ targets? failed)")
EXITED = re.compile(r"process didn't exit successfully")
LIST_ENTRY = re.compile(r"^(\S+): test$")
# The lines the conformance adapter prints of a case, and the ledger test of an
# entry, it was asked for by name: `conformance/<id>` and `ledger/<id>`.
CASE_PREFIXES = ("conformance/", "ledger/")
CASE_NAME = r"((?:conformance|ledger)/\S+)"
CASE_STARTED = re.compile(r"(?:^|\s)case " + CASE_NAME + r" started$")
CASE_SAID = re.compile(r"(?:^|\s)case " + CASE_NAME + r" said (.*)$")
CASE_UNKNOWN = re.compile(
    r"(?:^|\s)case " + CASE_NAME + r": no (?:case of the manifest|entry of the ledger) has this id$")
# What a compiler or Lean says when it rejects the code, and what a failure
# that a second run may pass says beside it (`recurs`).
RUST_LOCATION = re.compile(r"^\s*--> \S+\.rs:\d+:\d+")
RUST_ERROR = re.compile(r"^error(\[E\d+\])?: ")
RUST_GAVE_UP = re.compile(r"^error: could not compile `")
C_ERROR = re.compile(r"^[^:\s][^:]*\.(?:c|h|cc|cpp):\d+:\d+: error: ")
LEAN_ERROR = re.compile(r"^error: [^:\s]+\.lean:\d+:\d+")
LEAN_WARNING = re.compile(r"^warning: [^:\s]+\.lean:\d+:\d+")
LEAN_FAILED = re.compile(r"^Some required targets logged failures:")
PASSING_FAILURE = re.compile(
    r"^== STOP "
    r"|^== END \S+: [\d.]+ s, exit (?:124|137) =="
    r"|reached its memory limit"
    r"|Lean exited with code 137"
    r"|\(signal: \d+"
    r"|No space left on device"
    r"|^error: linking with "
    r"|failed to (?:download|fetch) "
    r"|[Cc]ould not resolve host")


def recurs(lines):
    """Whether the lines show code a compiler or Lean rejects, and no failure
    that a second run may pass."""
    rust_location = rust_gave_up = c_error = lean_error = lean_warning = lean_failed = False
    after_error = 0
    for line in lines:
        if PASSING_FAILURE.search(line):
            return False
        if RUST_ERROR.match(line):
            after_error = 8
        elif after_error:
            after_error -= 1
            rust_location = rust_location or bool(RUST_LOCATION.match(line))
        rust_gave_up = rust_gave_up or bool(RUST_GAVE_UP.match(line))
        c_error = c_error or bool(C_ERROR.match(line))
        lean_error = lean_error or bool(LEAN_ERROR.match(line))
        lean_warning = lean_warning or bool(LEAN_WARNING.match(line))
        lean_failed = lean_failed or bool(LEAN_FAILED.match(line))
    return (rust_location and rust_gave_up) or c_error or lean_error or (lean_warning and lean_failed)


# A diagnostic of Lake's at a place in a source, and the lines that end its
# message.
LEAN_LOCATED = re.compile(r"^(?:error|warning): ([^:\s]+\.lean):(\d+):(\d+):? ?(.*)$")
LEAN_NEXT = re.compile(r"^(?:(?:error|warning|info|trace): |[✔✖⚠ℹ] |Some required |== |proof-check: )")
# A word at the start of a line, after attributes and modifiers: a command,
# which ends the declaration above it, and the name it declares where it has one.
# Any word counts, the project's own commands among them, so that a command not
# foreseen here gives no name and never the name above it.
LEAN_COMMAND = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe|nonrec|scoped|local)\s+)*"
    r"(#?[A-Za-z_]\w*)(?![\w'])(?:\s+([^\s:({\[⦃]+))?")
# The words at the start of a line that go on with the declaration above.
LEAN_CONTINUING = ("where", "termination_by", "decreasing_by")
# How a line begins that belongs to the declaration below it.
LEAN_AHEAD = ("@[", "/--", "/-!")
LEAN_NAMING = ("theorem", "lemma", "def", "abbrev", "instance")
# The most lines kept of one Lean message.
LEAN_MESSAGE_LINES = 40


def lean_declaration(path, line):
    """The name of the declaration that line `line` of the source falls in, or
    None where the command above it names none or the source cannot be read."""
    try:
        with open(path, encoding="utf-8", errors="replace") as handle:
            source = handle.read().split("\n")
    except OSError:
        return None
    for text in reversed(source[:line]):
        command = LEAN_COMMAND.match(text)
        if command and command.group(1) not in LEAN_CONTINUING:
            if command.group(1) in LEAN_NAMING and command.group(2):
                return command.group(2).rstrip(".")
            return None
        if not command and text.startswith(LEAN_AHEAD):
            return None
    return None


def lean_part_suites(job, lines, proof):
    """One unit not built for each diagnostic of Lake's at a place in a source,
    where the lines show code Lean rejects; none otherwise."""
    if not recurs(lines):
        return []
    found, message = [], None
    for line in lines:
        located = LEAN_LOCATED.match(line)
        if located:
            path, row, column, said = located.groups()
            message = [said]
            found.append((path, int(row), int(column), message))
        elif LEAN_NEXT.match(line):
            message = None
        elif message is not None and len(message) < LEAN_MESSAGE_LINES:
            message.append(line)
    suites, named = [], {}
    for path, row, column, message in found:
        place = f"{path}:{row}:{column}"
        named[place] = named.get(place, 0) + 1
        again = f" #{named[place]}" if named[place] > 1 else ""
        declaration = lean_declaration(os.path.join(proof, path), row)
        inside = f" ({declaration})" if declaration else ""
        said = "\n".join(message).strip()
        suites.append(suite(f"{job}: {place}{again}", error=f"{place}{inside}: {said}", error_type="recurs"))
    return suites


STOPPED = "stopped: the fast check's time ran out"
NOT_RUN = "not run: the fast check's time was used up"


def clean(text):
    return NOT_XML.sub("�", COLOUR.sub("", text))


def lines_of(paths, stamped):
    for path in paths:
        try:
            with open(path, encoding="utf-8", errors="replace") as handle:
                for line in handle:
                    line = line.rstrip("\r\n")
                    if stamped:
                        line = line.split(" ", 1)[1] if " " in line else ""
                    yield COLOUR.sub("", line).rstrip("\r")
        except FileNotFoundError:
            continue


class Binary:
    """A test binary cargo ran: its cases in the order libtest reported them."""

    def __init__(self, name, key):
        self.name = name
        self.key = key
        self.cases = {}
        self.times = {}
        self.outputs = {}
        self.listed = []
        self.ended = False
        self.why = None
        self.started = []
        self.unknown = []


def parse(lines):
    """The binaries cargo built, those it ran, and the first compiler error."""
    built, ran = [], []
    first_error = None
    binary = None
    section = None  # None, "outputs" or "list" once libtest prints failures:
    output = None
    for line in lines:
        executable = EXECUTABLE.match(line)
        if executable:
            key = executable.group(1) + " " + executable.group(2)
            if key not in [k for _, k in built]:
                built.append((executable.group(1), key))
            continue
        running = RUNNING.match(line)
        if running:
            binary = Binary(running.group(1), running.group(1) + " " + running.group(2))
            ran.append(binary)
            section, output = None, None
            continue
        if first_error is None and COMPILE_ERROR.match(line):
            first_error = line
        if binary is None:
            continue
        if binary.ended:
            if binary.why is None and EXITED.search(line):
                binary.why = line.strip()
            continue
        case = CASE_STARTED.search(line)
        if case:
            binary.started.append(case.group(1))
            continue
        case = CASE_SAID.search(line)
        if case:
            binary.outputs.setdefault(case.group(1), []).append(case.group(2))
            continue
        case = CASE_UNKNOWN.search(line)
        if case:
            binary.unknown.append(case.group(1))
            continue
        if SUMMARY.match(line):
            binary.ended = True
            output = None
            continue
        if line == "failures:":
            section = "outputs" if section is None else "list"
            output = None
            continue
        if section == "outputs":
            header = OUTPUT.match(line)
            if header:
                output = header.group(1)
                binary.outputs[output] = []
            elif output is not None:
                binary.outputs[output].append(line)
            continue
        if section == "list":
            listed = LISTED.match(line)
            if listed:
                binary.listed.append(listed.group(1))
            continue
        taken = TIME.search(line)
        result = RESULT.search(TIME.sub("", line) if taken else line)
        if result:
            word = result.group(2)
            outcome = "passed" if word == "ok" else "failed" if word == "FAILED" else "skipped"
            binary.cases[result.group(1)] = outcome
            if taken:
                binary.times[result.group(1)] = taken.group(1)
            continue
        if EXITED.search(line):
            binary.why = line.strip()
    for each in ran:
        for name in each.listed:
            each.cases.setdefault(name, "failed")
    return built, ran, first_error


def listed(paths):
    """Each name libtest listed, with the keys of the binaries that hold it."""
    held = {}
    key = None
    for line in lines_of(paths, False):
        running = RUNNING.match(line)
        if running:
            key = running.group(1) + " " + running.group(2)
            continue
        entry = LIST_ENTRY.match(line)
        if entry and key is not None:
            held.setdefault(entry.group(1), []).append(key)
    return held


def suite(name, cases=(), error=None, times=None, error_type=None):
    """A testsuite. `times` maps a case to the seconds libtest reported, and
    `error_type` is the `type` of its own error."""
    times = times or {}
    out = [f"  <testsuite name={quoteattr(clean(name))} tests=\"{len(cases)}\""
           f" failures=\"{sum(1 for _, o, _ in cases if o == 'failed')}\""
           f" errors=\"{(1 if error else 0) + sum(1 for _, o, _ in cases if o == 'stopped')}\""
           f" skipped=\"{sum(1 for _, o, _ in cases if o in ('skipped', 'not run'))}\">"]
    for case, outcome, said in cases:
        head = f"    <testcase name={quoteattr(clean(case))} classname={quoteattr(clean(name))}"
        if case in times:
            head += f' time="{times[case]}"'
        if outcome == "passed" and said:
            out.append(head + "><system-out>" + escape(clean(said)) + "</system-out></testcase>")
        elif outcome == "passed":
            out.append(head + "/>")
        elif outcome == "skipped" and said:
            out.append(head + f"><skipped message={quoteattr(clean(said))}/></testcase>")
        elif outcome == "skipped":
            out.append(head + "><skipped/></testcase>")
        elif outcome == "not run":
            out.append(head + f"><skipped message={quoteattr(clean(said))}/></testcase>")
        elif outcome == "stopped":
            out.append(head + f"><error message={quoteattr(clean(said))}/></testcase>")
        else:
            out.append(head + "><failure message=\"failed\">"
                       + escape(clean(said)) + "</failure></testcase>")
    if error:
        first, _, rest = error.partition("\n")
        kind = f" type={quoteattr(error_type)}" if error_type else ""
        out.append(f"    <error{kind} message={quoteattr(clean(first))}>"
                   + escape(clean(error)) + "</error>")
    out.append("  </testsuite>")
    return "\n".join(out)


def job_results(job, logs, stamped, steps, tests_step,
                named=(), held=None, cases_log=None, budget_out=None, refused=(), note="",
                skipped=()):
    built, ran, first_error = parse(lines_of(logs, stamped))
    # A run of named cases alone runs no binary of the ordinary run.
    ordinary_ran = bool(ran) or not cases_log
    case_run = None
    if cases_log:
        _, case_ran, _ = parse(lines_of([cases_log], stamped))
        for binary in case_ran:
            # The corpus test walked only the named cases: its own result is
            # theirs, said case by case.
            binary.cases = {k: v for k, v in binary.cases.items() if k.startswith(CASE_PREFIXES)}
        case_run = case_ran[-1] if case_ran else None
        ran = ran + case_ran
    held = held or {}
    # Under a stop for time, the binary that was running then, and every
    # binary built and not started, is the stop's and not a unit not built.
    stopped_key = None
    if budget_out is not None and ran and not ran[-1].ended:
        stopped_key = ran[-1].key
    stopped_message = (f"{STOPPED}: the tests had {budget_out} s, used up while this test ran"
                       if budget_out is not None else None)
    not_run_message = (f"{NOT_RUN}: the tests had {budget_out} s, used up before this test started"
                       if budget_out is not None else None)
    added = {binary.key: [] for binary in ran}
    reported = {case for binary in ran for case in binary.cases}
    started_keys = {binary.key for binary in ran}
    for name in named:
        if name in reported:
            continue
        if name.startswith(CASE_PREFIXES):
            if case_run is None:
                if budget_out is not None:
                    added.setdefault(None, []).append((name, "not run", not_run_message))
                continue
            if name in case_run.unknown:
                continue
            began = name in case_run.started
            if budget_out is not None and case_run.key == stopped_key:
                outcome = ("stopped", stopped_message) if began else ("not run", not_run_message)
                added[case_run.key].append((name,) + outcome)
            elif began or not case_run.ended or case_run.why:
                said = ("the corpus test ended while it ran this case, before its verdict; the job's log says why"
                        if began else "the corpus test ended before it reached this case; the job's log says why")
                added[case_run.key].append((name, "failed", said))
            continue
        if budget_out is None:
            continue
        keys = held.get(name, [])
        if not keys:
            continue
        if stopped_key in keys:
            added[stopped_key].append((name, "stopped", stopped_message))
        elif not any(key in started_keys for key in keys):
            added.setdefault(None, []).append((name, "not run", not_run_message))
    suites = []
    problems = False
    any_failed = False
    for binary in ran:
        cases = []
        for case, outcome in binary.cases.items():
            said = ""
            if outcome == "failed":
                any_failed = True
                said = "\n".join(binary.outputs.get(case, [])).strip()[-KEPT:]
                said = said or "the test failed; libtest printed nothing for it"
            elif outcome in ("passed", "skipped"):
                # What the adapter said of a case that passed, or why it
                # skipped one, such as an entry the draft's rules cannot yet
                # judge.
                said = "\n".join(binary.outputs.get(case, [])).strip()[-KEPT:]
            cases.append((case, outcome, said))
        for case in added.get(binary.key, []):
            any_failed = any_failed or case[1] == "failed"
            cases.append(case)
        suites.append(suite(binary.name, cases, times=binary.times))
        if not binary.ended and binary.key != stopped_key:
            problems = True
            why = binary.why or "cargo printed no reason"
            suites.append(suite(binary.name, error=f"the test binary ended before libtest printed its result: {why}"))
    for name, key in built:
        if key not in started_keys and budget_out is None and ordinary_ran:
            problems = True
            suites.append(suite(name, error="the test binary was built but did not run: cargo stopped before it"))
    if added.get(None):
        suites.append(suite(job, added[None]))
    if skipped:
        # A skipped name is said as a test not run, which the suite renders as a
        # skipped testcase that carries its reason.
        suites.append(suite(job, [(name, "not run", why) for name, why in skipped]))
    if refused:
        suites.append(suite(job, [(name, "failed", why) for name, why in refused]))
    explained = (any_failed or budget_out is not None) and not problems
    reasons = []
    for outcome, name in steps:
        if outcome in ("success", "skipped") and not (name == tests_step and outcome == "skipped"):
            continue
        if name == tests_step and outcome == "failure" and explained:
            continue
        if outcome == "skipped":
            reasons.append(f"the step {name} did not run: a step before it failed, as the job's log says")
        elif outcome == "failure":
            reasons.append(f"the step {name} failed")
        else:
            reasons.append(f"the step {name} ended {outcome}")
    if reasons:
        error = reasons[0]
        if first_error:
            error += ": " + first_error
        error += "\n" + "\n".join(reasons[1:]) if len(reasons) > 1 else ""
        if note and ("failure", tests_step) in (tuple(step) for step in steps):
            error = note + "\n" + error
        ran_to_failure = all(outcome in ("success", "failure", "skipped") for outcome, _ in steps)
        kind = "recurs" if ran_to_failure and recurs(lines_of(logs, stamped)) else None
        suites.append(suite(job, error=error, error_type=kind))
    elif not suites:
        suites.append(suite(job))
    return suites


def write(path, suites):
    directory = os.path.dirname(path)
    if directory:
        os.makedirs(directory, exist_ok=True)
    with open(path, "w", encoding="utf-8") as handle:
        handle.write("<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n<testsuites>\n")
        for each in suites:
            handle.write(each + "\n")
        handle.write("</testsuites>\n")


def stage_rows(records, require_records):
    """The stages the records name, each (label, seconds, budget), the budget a text, empty for none."""
    rows = []
    for record in records:
        path = record + ".stages"
        try:
            with open(path, encoding="utf-8") as handle:
                lines = handle.read().splitlines()
        except FileNotFoundError:
            if require_records:
                raise
            continue
        first = len(rows)
        for line in lines:
            if not line.strip():
                continue
            fields = line.split("\t")
            if len(fields) != 3 or not fields[0]:
                raise ValueError("%s: not a stage line: %r" % (path, line))
            float(fields[1])
            if fields[2]:
                float(fields[2])
            rows.append(tuple(fields))
        if require_records and (len(rows) == first or any(not budget for _, _, budget in rows[first:])):
            raise ValueError(f"{path}: expected at least one stage and a budget for each stage")
    return rows


def records_supported(records, wrapper=os.path.join(".github", "run-check.pl")):
    """Whether the stages can be read from the records: a stage file or a pending
    write exists, or the wrapper of the checked-out commit records stages."""
    if any(os.path.exists(record + suffix) for record in records for suffix in (".stages", ".pending")):
        return True
    try:
        with open(wrapper, encoding="utf-8") as handle:
            return ".stages" in handle.read()
    except FileNotFoundError:
        return False


def write_stages(command, job, unit, out_dir, records, require_records=False):
    """Write the timing files and return their directory if there are stage rows."""
    rows = stage_rows(records, require_records)
    for name in (command, job):
        if name in ("", ".", "..") or re.search(r'[\\/:*?"<>|]', name):
            raise ValueError(f"{name!r} cannot be used in a stage artifact path")
    directory = os.path.join(out_dir, job)
    os.makedirs(directory, exist_ok=True)
    budgets = {}
    for label, _, budget in rows:
        if budget:
            budgets[label] = budget
    with open(os.path.join(directory, command + ".seconds.csv"), "w", encoding="utf-8", newline="") as handle:
        out = csv.writer(handle, lineterminator="\n")
        out.writerow(["command", "step", "unit", "seconds"])
        for label, seconds, _ in rows:
            out.writerow([command, label, unit, seconds])
    budget_path = os.path.join(directory, command + ".budgets.csv")
    if budgets:
        with open(budget_path, "w", encoding="utf-8", newline="") as handle:
            out = csv.writer(handle, lineterminator="\n")
            out.writerow(["command", "step", "unit", "budget"])
            for label, budget in budgets.items():
                out.writerow([command, label, unit, budget])
    elif os.path.exists(budget_path):
        os.unlink(budget_path)
    return directory if rows else None


def runner_cpu():
    if sys.platform == "linux":
        with open("/proc/cpuinfo", encoding="utf-8") as handle:
            info = handle.read()
        models = re.findall(r"^model name[ \t]*:[ \t]*(.*)$", info, re.MULTILINE)
        vcpus = len(re.findall(r"^processor[ \t]*:", info, re.MULTILINE))
    elif sys.platform == "darwin":
        cpu, count = subprocess.check_output(
            ["sysctl", "-n", "machdep.cpu.brand_string", "hw.logicalcpu"],
            encoding="utf-8", timeout=10).splitlines()
        models = [cpu]
        vcpus = int(count)
    elif sys.platform == "win32":
        *models, count = subprocess.check_output(
            ["pwsh", "-NoProfile", "-NonInteractive", "-Command",
             "$ErrorActionPreference = 'Stop'; "
             "$processors = Get-CimInstance Win32_Processor; "
             "$processors.Name; "
             "($processors | Measure-Object -Property NumberOfLogicalProcessors -Sum).Sum"],
            encoding="utf-8", timeout=10).splitlines()
        vcpus = int(count)
    else:
        raise ValueError(f"no CPU probe for {sys.platform}")

    models = {model.strip() for model in models}
    if len(models) != 1:
        raise ValueError("expected one CPU model")
    cpu = models.pop()
    if not cpu or re.search(r"[\x00-\x1f\x7f-\x9f]", cpu):
        raise ValueError("invalid CPU model")
    if vcpus <= 0:
        raise ValueError("expected a positive number of logical processors")
    return cpu, vcpus


def write_machine(directory):
    fields = {}
    for name in ("RUNNER_ARCH", "ImageOS", "ImageVersion"):
        value = os.environ.get(name, "").strip()
        if not value or re.search(r"[\s\x00-\x1f\x7f-\x9f]", value):
            raise ValueError(f"{name} is missing or invalid")
        fields[name] = value
    cpu, vcpus = runner_cpu()
    with tempfile.TemporaryDirectory(dir=directory) as scratch:
        path = os.path.join(scratch, "machine.csv")
        with open(path, "w", encoding="utf-8", newline="") as handle:
            out = csv.writer(handle, lineterminator="\n")
            out.writerow(["cpu", "architecture", "vcpus", "image", "version"])
            out.writerow([cpu, fields["RUNNER_ARCH"], vcpus, fields["ImageOS"], fields["ImageVersion"]])
        os.replace(path, os.path.join(directory, "machine.csv"))


def main(argv):
    parser = argparse.ArgumentParser(description="write JUnit XML for the wf-agents engine")
    commands = parser.add_subparsers(dest="command", required=True)
    stages = commands.add_parser("stages")
    stages.add_argument("--command", dest="stage_command", required=True)
    stages.add_argument("--job", required=True)
    stages.add_argument("--unit", required=True)
    stages.add_argument("--out-dir", required=True)
    stages.add_argument("--record", action="append", default=[], required=True)
    stages.add_argument("--require-records", action="store_true")
    stages.add_argument("--when-supported", action="store_true")
    again = commands.add_parser("recurs")
    again.add_argument("--log", action="extend", nargs="+", default=[], required=True)
    again.add_argument("--stamped", action="store_true")
    part = commands.add_parser("lean-part")
    part.add_argument("--job", required=True)
    part.add_argument("--proof", required=True)
    part.add_argument("--out", required=True)
    part.add_argument("--log", action="extend", nargs="+", default=[], required=True)
    job = commands.add_parser("job")
    job.add_argument("--job", required=True)
    job.add_argument("--out", required=True)
    job.add_argument("--log", action="append", default=[])
    job.add_argument("--stamped", action="store_true")
    job.add_argument("--tests-step")
    job.add_argument("--step", nargs=2, action="append", default=[], metavar=("OUTCOME", "NAME"))
    job.add_argument("--named")
    job.add_argument("--skipped")
    job.add_argument("--refused")
    job.add_argument("--listed", action="append", default=[])
    job.add_argument("--cases-log")
    job.add_argument("--budget-out", type=int)
    job.add_argument("--note", help="a file whose text leads the error of a failed --tests-step")
    args = parser.parse_args(argv)
    if args.command == "stages":
        if args.when_supported:
            if not records_supported(args.record):
                return 0
            output = os.environ.get("GITHUB_OUTPUT")
            if output:
                with open(output, "a", encoding="utf-8") as handle:
                    handle.write("recorded=true\n")
        try:
            directory = write_stages(args.stage_command, args.job, args.unit, args.out_dir, args.record,
                                     args.require_records)
        except (OSError, ValueError) as error:
            print(f"stage timing collection failed: {error}", file=sys.stderr)
            return 1
        if directory and os.environ.get("RUNNER_ENVIRONMENT") == "github-hosted":
            try:
                write_machine(directory)
            except (OSError, ValueError, subprocess.SubprocessError) as error:
                print(f"stage timing machine unavailable for {args.job}: {error}", file=sys.stderr)
        return 0
    if args.command == "recurs":
        if recurs(lines_of(args.log, args.stamped)):
            print("recurs=true")
        return 0
    if args.command == "lean-part":
        lines = list(lines_of(args.log, False))
        write(args.out, lean_part_suites(args.job, lines, args.proof))
        if recurs(lines):
            print("rejected=true")
        return 0
    named = [name for name in lines_of([args.named], False) if name] if args.named else []
    refused = [tuple(line.split("\t", 1)) for line in lines_of([args.refused], False)
               if "\t" in line] if args.refused else []
    skipped = [tuple(line.split("\t", 1)) for line in lines_of([args.skipped], False)
               if "\t" in line] if args.skipped else []
    note = "\n".join(lines_of([args.note], False)).strip() if args.note else ""
    write(args.out, job_results(args.job, args.log, args.stamped, args.step, args.tests_step,
                                named, listed(args.listed), args.cases_log, args.budget_out, refused, note,
                                skipped=skipped))
    return 0


SAMPLE = """\
   Compiling whitefoot v0.1.0
  Executable unittests src/lib.rs (target/gate/deps/whitefoot-0a1b)
  Executable unittests src/bin/whitefootc.rs (target/gate/deps/whitefootc-2c3d)
  Executable tests/corpus.rs (target/gate/deps/corpus-4e5f)
     Running unittests src/lib.rs (target/gate/deps/whitefoot-0a1b)

running 4 tests
test lexer::tests::reads_a_word ... ok
test semantic::tests::a_slow_one has been running for over 60 seconds
test semantic::tests::rejects_a_loan ... FAILED
test semantic::tests::panics_as_asked - should panic ... ok
test backend::tests::needs_a_host ... ignored, needs io_uring
test semantic::tests::a_slow_one ... ok

failures:

---- semantic::tests::rejects_a_loan stdout ----
thread 'semantic::tests::rejects_a_loan' panicked at src/semantic/tests.rs:9:5:
assertion failed: rejected & <ok>

failures:
    semantic::tests::rejects_a_loan

test result: FAILED. 3 passed; 1 failed; 1 ignored; 0 measured; 0 filtered out; finished in 61.20s

error: test failed, to rerun pass `--lib`
"""

WORKFLOWS = os.path.join(os.path.dirname(os.path.abspath(__file__)), "workflows")

# The `gh` that tests of the workflows' steps put first on PATH
# (Tests.stage_tools). It answers only the calls the steps make and fails on
# any other, so a step that asked for something else shows. Each answer is
# written beforehand by stage_tools, so the script only counts the calls and
# prints a file: a step calls it hundreds of times in the self-test, and a
# program that started Python and read the whole state for each call took
# most of the self-test's processor time.
FAKE_GH = """#!/bin/sh
state=$FAKE_STATE
# The n-th call of a kind (counting from 0) takes the n-th answer, the last one repeating.
choose() {
    n=0
    [ ! -f "$state/$1-calls" ] || read -r n < "$state/$1-calls"
    echo $((n + 1)) > "$state/$1-calls"
    read -r total < "$state/$2-count"
    [ "$n" -lt "$total" ] || n=$((total - 1))
}
failing() {
    if [ -f "$state/$1-$n.fail" ]; then
        echo "gh: HTTP 502" >&2
        exit 1
    fi
}
case "$*" in
"api --paginate --slurp repos/test/repo/actions/runs/1/artifacts?per_page=100")
    choose listings listing
    failing listing
    cat "$state/listing-$n.json"
    ;;
"api --paginate --slurp repos/test/repo/actions/runs/1/jobs?filter=latest&per_page=100")
    if [ -f "$state/jobs-count" ]; then
        choose job-listings jobs
        failing jobs
        cat "$state/jobs-$n.json"
    else
        cat "$state/jobs.json"
    fi
    ;;
"api repos/test/repo/actions/artifacts/"*/zip)
    id=${2#repos/test/repo/actions/artifacts/}
    id=${id%/zip}
    if [ ! -f "$state/zip-$id" ]; then
        echo "gh: HTTP 404" >&2
        exit 1
    fi
    cat "$state/zip-$id"
    ;;
"api --paginate repos/test/repo/actions/runs/1/artifacts?per_page=100 --jq .artifacts[].name")
    choose listings listing
    [ ! -f "$state/listing-$n.fail" ] || exit 1
    cat "$state/names-$n"
    ;;
*)
    echo "unexpected gh call $*" >&2
    exit 2
    ;;
esac
"""

NEEDS_XML = """\
<?xml version="1.0" encoding="UTF-8"?>
<testsuites>
  <testsuite name="scope" tests="0" failures="0" errors="0" skipped="0">
  </testsuite>
  <testsuite name="reason" tests="0" failures="0" errors="0" skipped="0">
  </testsuite>
  <testsuite name="completion-linux" tests="0" failures="0" errors="1" skipped="0">
    <error message="the job completion-linux ended in failure; the run's list of jobs says which step">the job completion-linux ended in failure; the run's list of jobs says which step</error>
  </testsuite>
  <testsuite name="completion-windows" tests="0" failures="0" errors="1" skipped="0">
    <error message="the job completion-windows ended in cancelled; the run's list of jobs says which step">the job completion-windows ended in cancelled; the run's list of jobs says which step</error>
  </testsuite>
  <testsuite name="sanitized" tests="0" failures="0" errors="1" skipped="0">
    <error message="the job sanitized ended in unknown; the run's list of jobs says which step">the job sanitized ended in unknown; the run's list of jobs says which step</error>
  </testsuite>
  <testsuite name="odd" tests="0" failures="0" errors="1" skipped="0">
    <error message="the job odd ended in unknown; the run's list of jobs says which step">the job odd ended in unknown; the run's list of jobs says which step</error>
  </testsuite>
</testsuites>
"""

NEEDS_SAMPLE = {"scope": {"result": "success"}, "reason": {"result": "skipped"},
                "completion-linux": {"result": "failure"}, "completion-windows": {"result": "cancelled"},
                "sanitized": {}, "odd": None}


def results_job_steps(text, name="Test results"):
    """The steps, each a list of lines, of jobs with the given name or ID.

    Reads only the layout the repository's workflows use (jobs at two spaces,
    their keys at four, steps at six), with no YAML library."""
    jobs, current = [], None
    for line in text.split("\n"):
        if re.match(r"  [A-Za-z0-9_-]+:\s*$", line):
            current = []
            jobs.append(current)
        elif re.match(r"\S", line):
            current = None
        if current is not None:
            current.append(line)
    found = []
    for job in jobs:
        if f"    name: {name}" not in job and job[0] != f"  {name}:":
            continue
        steps = []
        for line in job[job.index("    steps:") + 1:]:
            if line.startswith("      - "):
                steps.append([])
            if steps:
                steps[-1].append(line)
        found.append(steps)
    return found


def step_run(step):
    """The text of the `run: |` block of a step, without its indentation."""
    if "        run: |" not in step:
        return ""
    body = []
    for line in step[step.index("        run: |") + 1:]:
        if line.strip() and not line.startswith(" " * 10):
            break
        body.append(line[10:])
    return "\n".join(body).rstrip("\n") + "\n"


def stage_judge(script):
    """The Python text of the stage check inside a step's script: the lines
    between its heredoc opening and `PY_CHECK_STAGES`."""
    lines = script.split("\n")
    start = next(number for number, line in enumerate(lines) if line.endswith("<<'PY_CHECK_STAGES'"))
    return "\n".join(lines[start + 1:lines.index("PY_CHECK_STAGES")])


class Tests(unittest.TestCase):
    def setUp(self):
        runner = patch.dict(os.environ, {"RUNNER_ENVIRONMENT": ""})
        runner.start()
        self.addCleanup(runner.stop)

    def skipped_message(self, case):
        skipped = case.find("skipped")
        self.assertIsNotNone(skipped, f"the testcase {case.get('name')!r} has no skipped element")
        return skipped.get("message")

    def log(self, text):
        handle = tempfile.NamedTemporaryFile("w", suffix=".log", delete=False)
        handle.write(text)
        handle.close()
        self.addCleanup(os.unlink, handle.name)
        return handle.name

    def test_each_reported_test_is_a_case_of_its_binary(self):
        built, ran, _ = parse(lines_of([self.log(SAMPLE)], False))
        self.assertEqual(len(built), 3)
        self.assertEqual(ran[0].name, "unittests src/lib.rs")
        self.assertEqual(ran[0].cases, {
            "lexer::tests::reads_a_word": "passed",
            "semantic::tests::rejects_a_loan": "failed",
            "semantic::tests::panics_as_asked": "passed",
            "backend::tests::needs_a_host": "skipped",
            "semantic::tests::a_slow_one": "passed",
        })
        self.assertIn("assertion failed", "\n".join(ran[0].outputs["semantic::tests::rejects_a_loan"]))

    def test_binaries_cargo_did_not_reach_are_not_built(self):
        suites = job_results("unit (ubuntu-24.04)", [self.log(SAMPLE)], False,
                             [("failure", "unit")], "unit")
        text = "\n".join(suites)
        self.assertIn('name="unittests src/bin/whitefootc.rs"', text)
        self.assertIn("did not run: cargo stopped before it", text)
        # The tests do not explain the step's failure while a binary did not run.
        self.assertIn('the step unit failed', text)

    def test_failed_tests_explain_the_tests_step(self):
        log = SAMPLE.replace("  Executable unittests src/bin/whitefootc.rs (target/gate/deps/whitefootc-2c3d)\n", "")
        log = log.replace("  Executable tests/corpus.rs (target/gate/deps/corpus-4e5f)\n", "")
        suites = job_results("unit (ubuntu-24.04)", [self.log(log)], False,
                             [("failure", "unit"), ("success", "Hold every stage to its time budget")], "unit")
        text = "\n".join(suites)
        self.assertNotIn("<error", text)
        self.assertIn('<failure message="failed">', text)
        self.assertIn("&amp; &lt;ok&gt;", text)

    def test_another_failed_step_is_said(self):
        log = self.log("     Running unittests src/lib.rs (target/gate/deps/whitefoot-0a1b)\n"
                       "test a::b ... ok\ntest result: ok. 1 passed; 0 failed\n")
        suites = job_results("unit (ubuntu-24.04)", [log], False,
                             [("success", "unit"), ("failure", "Hold every stage to its time budget")], "unit")
        self.assertIn('message="the step Hold every stage to its time budget failed"', suites[-1])

    def test_a_note_leads_the_error_of_a_failed_tests_step(self):
        note = self.log("proof-check: lack of memory: proof-build reached its limit\n")
        with tempfile.TemporaryDirectory() as directory:
            out = os.path.join(directory, "proof.xml")

            def error(step):
                self.assertEqual(main(["job", "--job", "proof", "--out", out, "--tests-step", "proof",
                                       "--step", step, "proof", "--note", note]), 0)
                found = ET.parse(out).getroot().find(".//error")
                return None if found is None else (found.get("message"), found.text)

            said = "proof-check: lack of memory: proof-build reached its limit"
            self.assertEqual(error("failure"), (said, said + "\nthe step proof failed"))
            self.assertIsNone(error("success"))

    def test_a_binary_that_stopped_early_is_not_built(self):
        log = self.log("     Running tests/corpus.rs (target/gate/deps/corpus-4e5f)\n"
                       "test programs::a ... ok\n"
                       "error: test failed, to rerun pass `--test corpus`\n\nCaused by:\n"
                       "  process didn't exit successfully: `corpus` (signal: 11, SIGSEGV)\n")
        suites = job_results("corpus (ubuntu-24.04)", [log], False, [("failure", "corpus")], "corpus")
        text = "\n".join(suites)
        self.assertIn("ended before libtest printed its result", text)
        self.assertIn("SIGSEGV", text)
        self.assertIn('message="the step corpus failed"', text)

    def test_a_build_failure_names_the_first_compiler_error(self):
        log = self.log("error[E0425]: cannot find value `x` in this scope\n"
                       "error: could not compile `whitefoot` (lib test) due to 1 previous error\n")
        suites = job_results("tests", [log], False,
                             [("failure", "Build the tests"), ("skipped", "Run the named tests")],
                             "Run the named tests")
        self.assertIn("the step Build the tests failed: error[E0425]: cannot find value", suites[0])

    def test_code_a_compiler_rejects_is_marked_to_recur(self):
        rust = ("error[E0425]: cannot find value `x` in this scope\n"
                "  --> src/lib.rs:3:5\n"
                "error: could not compile `whitefoot` (lib test) due to 1 previous error\n")
        for text in (
                rust,
                "src/backend/concurrent_map.c:12:3: error: use of undeclared identifier 'x'\n",
                "error: Whitefoot/Value.lean:3:2: unknown identifier 'x'\nerror: build failed\n",
                "warning: Whitefoot/Value.lean:3:2: unused\nSome required targets logged failures:\n",
        ):
            suites = job_results("job", [self.log(text)], False, [("failure", "Build")], None)
            self.assertIn('<error type="recurs" ', suites[0], text)
            self.assertTrue(recurs(lines_of([self.log(text)], False)), text)

    def test_a_failure_a_second_run_may_pass_is_not_marked(self):
        # A log that is marked alone, so that each line added to it is what
        # keeps the mark off.
        rejected = ("error: aborting\n  --> src/lib.rs:3:5\n"
                    "error: could not compile `whitefoot` (lib)\n")
        lean = "error: Whitefoot/Value.lean:3:2: unknown identifier 'x'\n"
        for text in (rejected, lean):
            suites = job_results("job", [self.log(text)], False, [("failure", "Build")], None)
            self.assertIn('<error type="recurs" ', suites[0], text)
        for passing in (
                "error: linking with `cc` failed: exit status: 1\n",
                "error: failed to download from `https://index.crates.io/x`\n",
                "warning: spurious network error: failed to fetch `x`\n",
                "curl: (6) Could not resolve host: github.com\n",
                "  process didn't exit successfully: `rustc` (signal: 9, SIGKILL: kill)\n",
                "No space left on device\n",
                "== STOP proof-build: deadline exceeded ==\n",
                "== END proof-build: 900.00 s, exit 124 ==\n",
                "== END proof-build: 900.00 s, exit 137 ==\n",
                "proof-check: proof-build reached its memory limit of 13935 MiB: x\n",
                "error: Lean exited with code 137\n",
        ):
            for text in (rejected + passing, lean + passing):
                suites = job_results("job", [self.log(text)], False, [("failure", "Build")], None)
                self.assertNotIn("recurs", suites[0], text)
        for text in (
                "",
                "error: could not compile `whitefoot` (lib)\n",
                "warning: Whitefoot/Value.lean:3:2: unused\n",
                "test a::b ... FAILED\n",
        ):
            suites = job_results("job", [self.log(text)], False, [("failure", "Build")], None)
            self.assertNotIn("recurs", suites[0], text)
        for outcome in ("cancelled", "timed_out"):
            suites = job_results("job", [self.log(lean)], False, [(outcome, "Build")], None)
            self.assertNotIn("recurs", suites[0], outcome)

    def test_recurs_reads_every_log_that_one_flag_names(self):
        # A workflow hands `--log` the files a glob matched.
        logs = [self.log("note: nothing here\n"),
                self.log("src/backend/heap.c:88:33: error: use of undeclared identifier 'x'\n")]
        said = subprocess.run([sys.executable, "-B", os.path.abspath(__file__), "recurs", "--log", *logs],
                              check=True, capture_output=True, text=True).stdout
        self.assertEqual(said, "recurs=true\n")

    def test_the_windows_io_job_says_whether_a_compiler_rejected_its_code(self):
        # It compiles code no other check of a merge compiles.
        with open(os.path.join(WORKFLOWS, "io-hosts.yml"), encoding="utf-8") as handle:
            job = handle.read().split("\n  completion-windows:\n", 1)[1].split("\n  results:\n", 1)[0]
        self.assertIn("\n      recurs: ${{ steps.recurs.outputs.recurs }}\n", job)
        steps = re.split(r"\n(?=      - )", job)
        [said] = [step for step in steps if "\n        id: recurs\n" in step]
        for part in ("steps.windows-test-images.outcome == 'failure'",
                     "steps.windows-checks.outcome == 'failure'",
                     "junit.py recurs --log", "/build-logs/*.log"):
            self.assertIn(part, said)
        for compiling in ("windows-test-images", "windows-checks"):
            [step] = [step for step in steps if "\n        id: %s\n" % compiling in step]
            self.assertIn('| tee "$RUNNER_TEMP/build-logs/', step, compiling)

    def test_a_push_to_main_is_compared_with_its_previous_tip_by_every_check(self):
        with open(os.path.join(WORKFLOWS, "gate.yml"), encoding="utf-8") as handle:
            lines = handle.read().split("\n")
        start = lines.index("      - name: Select the design review base")
        end = next(i for i in range(start + 1, len(lines)) if lines[i].startswith("      - "))
        script = step_run(lines[start:end])
        for event, ref, commit, lot, moved in (
                ("push", "refs/heads/main", "", "", True),
                ("push", "refs/heads/work", "", "", False),
                ("pull_request", "refs/pull/1/merge", "", "", False),
                ("push", "refs/heads/main", "a" * 40, "", False),
        ):
            with tempfile.TemporaryDirectory() as temp:
                os.makedirs(os.path.join(temp, "design", "skill"))
                with open(os.path.join(temp, "design", "skill", "review-base.sh"), "w") as handle:
                    handle.write("echo previous\n")
                env_file = os.path.join(temp, "env")
                subprocess.run(["bash", "-e", "-c", "git() { :; }\n" + script], check=True, cwd=temp,
                               env={**os.environ, "GITHUB_EVENT_NAME": event, "GITHUB_REF": ref,
                                    "ENGINE_COMMIT": commit, "WHITEFOOT_LOT_MANIFEST": lot, "PUSH_BEFORE": "b",
                                    "REVIEW_BASE": "pinned", "GITHUB_ENV": env_file})
                with open(env_file, encoding="utf-8") as handle:
                    written = handle.read().splitlines()
                self.assertEqual("REVIEW_BASE=previous" in written, moved, (event, ref, commit, written))

    def test_stamped_lines_lose_their_time(self):
        log = self.log("1.000      Running unittests src/lib.rs (target/gate/deps/whitefoot-0a1b)\n"
                       "1.100 test a::b ... ok\n2.000 test result: ok. 1 passed\n")
        _, ran, _ = parse(lines_of([log], True))
        self.assertEqual(ran[0].cases, {"a::b": "passed"})

    def test_a_passing_check_writes_an_empty_suite(self):
        self.assertEqual(job_results("static", [], False, [("success", "static")], None),
                         [suite("static")])

    def assert_batch_receipt_upload(self, step):
        self.assertEqual(step[0].strip(), "- uses: actions/upload-artifact@v7")
        lines = [line.strip() for line in step]
        self.assertIn("if: ${{ inputs.batch_manifest != '' }}", lines)
        self.assertIn("name: lot-check-${{ github.run_attempt }}", lines)
        self.assertIn("path: ${{ runner.temp }}/lot-check.json", lines)
        self.assertIn("if-no-files-found: error", lines)
        self.assertFalse(any(line.startswith("continue-on-error:") for line in lines))

    def test_fast_proof_uploads_its_stage_times_with_junit(self):
        with open(os.path.join(WORKFLOWS, "fast.yml"), encoding="utf-8") as handle:
            workflow = handle.read()
        [proof] = results_job_steps(workflow, "proof")
        [results] = results_job_steps(workflow, "results")
        publishers = [step for step in proof if step[0].strip() == "- name: Write the stage seconds"]
        self.assertEqual(len(publishers), 1, "the fast proof job must publish its stage seconds")
        [budget_step] = [step for step in proof if step[0].strip() == "- name: Hold the proof stages to their budgets"]
        [report_step] = [step for step in proof if step[0].strip() == "- name: Name the results"]
        self.assertLess(proof.index(publishers[0]), proof.index(budget_step))
        self.assertLess(proof.index(budget_step), proof.index(report_step))
        self.assertIn("          TIMING: ${{ steps.timing.outcome }}", report_step)
        self.assertIn("          BUDGET: ${{ steps.budget.outcome }}", report_step)
        [upload] = [step for step in proof if "          name: junit-proof" in step]
        self.assertIn("          path: ${{ runner.temp }}/junit", upload)
        # The results job collects every `junit-*` artifact, the proof job's included.
        [published] = [step for step in results if "          name: test-results" in step]
        self.assertIn("          path: ${{ runner.temp }}/collected", published)
        [collect] = [step for step in results if step[0].strip() == "- name: Collect the latest results of each job"]
        self.assertIn('startswith("junit-")', "\n".join(collect))

        with tempfile.TemporaryDirectory() as directory:
            record = os.path.join(directory, "time-budget-overruns.txt")
            output = os.path.join(directory, "junit")
            os.mkdir(output)
            os.mkdir(record + ".pending")
            tools = os.path.join(directory, "proof-check")
            os.mkdir(tools)
            with open(record, "w", encoding="utf-8") as handle:
                handle.write("  ENFORCED: proof-build-unestimated took 558.0 s, over its 290 s linux budget\n")
            with open(record + ".stages", "w", encoding="utf-8") as handle:
                handle.write("proof-build-unestimated\t558.020\t290\nproof-syntax\t1.000\t10\n")
            xml = os.path.join(output, "proof.xml")
            write(xml, [suite("proof")])
            with open(xml, "rb") as handle:
                before = handle.read()

            def run(step, checkout=os.path.dirname(os.path.dirname(WORKFLOWS)), **env):
                return subprocess.run(["bash", "-ec", step_run(step)], capture_output=True, text=True,
                                      cwd=checkout,
                                      env={**os.environ, "RUNNER_TEMP": directory, "PROOF_CHECK": tools,
                                           "GITHUB_SHA": "HEAD", "GITHUB_OUTPUT": os.path.join(directory, "outputs"),
                                           "STAGE": "success", "WHITEFOOT_TIME_BUDGET_RECORD": record,
                                           "CHOSEN": "skipped", "JOIN": "skipped", "PARTS": "skipped", "SAID": "",
                                           **env})

            def report(stage, timing, budget, scratch=directory, **env):
                result = run(report_step, STAGE=stage, TIMING=timing, BUDGET=budget, RUNNER_TEMP=scratch, **env)
                self.assertEqual(result.returncode, 0, result.stderr)
                return ET.parse(os.path.join(scratch, "junit", "proof.xml")).find("testsuite/error")

            def check_published(stage, scratch):
                published = run(publishers[0], STAGE=stage, RUNNER_TEMP=scratch, RUNNER_ENVIRONMENT="github-hosted",
                                RUNNER_ARCH="X64", ImageOS="proof-image", ImageVersion="20261216.42.0")
                self.assertEqual(published.returncode, 0, published.stderr)
                files = os.path.join(scratch, "junit", "proof")
                for kind, values in (("seconds", ("558.020", "1.000")), ("budgets", ("290", "10"))):
                    with open(os.path.join(files, f"proof.{kind}.csv"), encoding="utf-8") as handle:
                        column = "budget" if kind == "budgets" else kind
                        self.assertEqual(list(csv.reader(handle)), [
                            ["command", "step", "unit", column],
                            ["proof", "proof-build-unestimated", "proof", values[0]],
                            ["proof", "proof-syntax", "proof", values[1]],
                        ])
                with open(os.path.join(files, "machine.csv"), encoding="utf-8") as handle:
                    header, machine = csv.reader(handle)
                self.assertEqual(header, ["cpu", "architecture", "vcpus", "image", "version"])
                cpu, architecture, vcpus, image, version = machine
                self.assertTrue(cpu.strip())
                self.assertGreater(int(vcpus), 0)
                self.assertEqual((architecture, image, version), ("X64", "proof-image", "20261216.42.0"))

            check_published("success", directory)
            with open(xml, "rb") as handle:
                self.assertEqual(handle.read(), before)
            overrun = run(budget_step)
            self.assertEqual(overrun.returncode, 0, overrun.stderr)
            self.assertIn("overruns are listed and do not fail the job", overrun.stdout)
            self.assertIsNone(report("success", "success", "success"))
            self.assertIsNone(report("success", "success", "success", JOIN="success", PARTS="success"))
            self.assertIn("the step Require the choice of the kept build failed",
                          report("skipped", "skipped", "skipped", CHOSEN="failure").get("message"))

            # A divided check whose stages all pass fails for a part that did not
            # pass or whose products are not there, and says which.
            [require] = [step for step in proof if step[0].strip() == "- name: Require every part"]
            self.assertLess(proof.index(require), proof.index(report_step))
            self.assertIn("          RESULT: ${{ needs.proof-part.result }}", require)
            for result, listed, missing, said in (
                    ("success", "0 success 70\n1 success 71\n", "", None),
                    ("cancelled", "0 success 70\n1 cancelled -\n2 failure 72\n", "",
                     "not every Lean part passed: 1 ended in cancelled, 2 ended in failure"),
                    ("failure", "", "0\n1\n", "not every Lean part passed: the parts together ended in failure; "
                                              "the products of these Lean parts were not found: 0 1"),
                    ("success", "0 success 70\n1 success -\n", "1\n",
                     "the products of these Lean parts were not found: 1")):
                with self.subTest(result=result, listed=listed), tempfile.TemporaryDirectory() as scratch:
                    for name, text in (("parts.txt", listed), ("parts-missing", missing)):
                        with open(os.path.join(scratch, name), "w", encoding="utf-8") as handle:
                            handle.write(text)
                    outputs = os.path.join(scratch, "outputs")
                    done = run(require, RUNNER_TEMP=scratch, GITHUB_OUTPUT=outputs, RESULT=result)
                    self.assertEqual(done.returncode, 0 if said is None else 1, done.stdout + done.stderr)
                    if said is None:
                        self.assertFalse(os.path.exists(outputs))
                        continue
                    self.assertIn("::error::" + said, done.stdout)
                    with open(outputs, encoding="utf-8") as handle:
                        self.assertEqual(handle.read(), f"said={said}\n")
                    self.assertEqual(report("success", "success", "success", JOIN="success", PARTS="failure",
                                            SAID=said).get("message"), f"the step Require every part ({said}) failed")

            failed = os.path.join(directory, "failed-proof")
            check_published("failure", failed)
            self.assertEqual(report("failure", "success", "success", failed).get("message"),
                             "the step proof failed")

            with open(record, "w", encoding="utf-8") as handle:
                handle.write("  TABLE: missing proof-build budget\n")
            bad_budget = run(budget_step)
            self.assertEqual(bad_budget.returncode, 1, bad_budget.stdout + bad_budget.stderr)
            self.assertIn("TIME BUDGET TABLE FAULT", bad_budget.stdout)
            self.assertEqual(report("success", "success", "failure").get("message"),
                             "the step Hold the proof stages to their budgets failed")

            os.unlink(record + ".stages")
            missing = run(publishers[0])
            self.assertEqual(missing.returncode, 1, missing.stderr)
            self.assertIn(record + ".stages", missing.stderr)
            self.assertEqual(report("success", "failure", "success").get("message"),
                             "the step Write the stage seconds failed")
            self.assertEqual(report("failure", "failure", "failure").get("message").splitlines()[0],
                             "the step proof failed")

            os.rmdir(record + ".pending")
            with open(record, "w", encoding="utf-8") as handle:
                handle.write("  COLLECTION: proof-build-cached: could not create the stage record\n")
            verdict_flag = os.path.join(directory, "verdict-output")
            missing = run(publishers[0], GITHUB_OUTPUT=verdict_flag)
            self.assertEqual(missing.returncode, 1, missing.stderr)
            self.assertIn(record + ".stages", missing.stderr)
            with open(verdict_flag, encoding="utf-8") as handle:
                self.assertEqual(handle.read(), "recorded=true\n")
            collection = run(budget_step)
            self.assertEqual(collection.returncode, 1, collection.stdout + collection.stderr)
            self.assertIn("STAGE TIMING COLLECTION FAILED", collection.stdout)
            self.assertEqual(report("success", "failure", "failure").get("message"),
                             "the step Write the stage seconds failed")

            legacy_checkout = os.path.join(directory, "legacy-checkout")
            os.makedirs(os.path.join(legacy_checkout, ".github"))
            with open(os.path.join(legacy_checkout, ".github", "run-check.pl"), "w", encoding="utf-8") as handle:
                handle.write("# Reports budget overruns only.\n")
            with open(record, "w", encoding="utf-8") as handle:
                handle.write("  ENFORCED: proof-build-cached exceeded its budget\n")
            legacy = os.path.join(directory, "legacy")
            # The step reads the script of the workflow revision from the repository, whichever
            # directory the checked commit is in.
            git_dir = subprocess.run(["git", "rev-parse", "--absolute-git-dir"], capture_output=True, text=True,
                                     check=True, cwd=os.path.dirname(os.path.dirname(WORKFLOWS))).stdout.strip()
            skipped = run(publishers[0], checkout=legacy_checkout, RUNNER_TEMP=legacy, GIT_DIR=git_dir)
            self.assertEqual(skipped.returncode, 0, skipped.stderr)
            self.assertFalse(os.path.exists(legacy))
            self.assertIsNone(report("success", "success", "skipped"))

    def test_fast_tests_job_records_its_build_stage_alone(self):
        # The engine compares the seconds of one step and unit across runs, so the tests job
        # reports only its build, under the programs it built: what the list and the runs
        # take follows the names a request gives.
        with open(os.path.join(WORKFLOWS, "fast.yml"), encoding="utf-8") as handle:
            workflow = handle.read()
        root = os.path.dirname(os.path.dirname(WORKFLOWS))
        [steps] = results_job_steps(workflow, "tests")

        def named(name):
            [step] = [step for step in steps if step[0].strip() == f"- name: {name}"]
            return step

        recorder, build, run = (named(name) for name in
                                ("Name the time-budget record", "Build the tests", "Run the named tests"))
        publisher, budget = named("Write the stage seconds"), named("Hold the tests stages to their budgets")
        report = named("Name the results")
        self.assertEqual([steps.index(step) for step in (recorder, build, run, publisher, budget, report)],
                         sorted(steps.index(step) for step in (recorder, build, run, publisher, budget, report)))
        # run-check.pl writes a stage line wherever it is given the record: the build step alone.
        self.assertEqual([step[0].strip() for step in steps
                          if any("WHITEFOOT_TIME_BUDGET_RECORD" in line for line in step)],
                         ["- name: Build the tests"])
        self.assertIn("          WHITEFOOT_TIME_BUDGET_RECORD: ${{ env.BUILD_BUDGET_RECORD }}", build)
        condition = "\n".join(publisher)
        for part in ("!cancelled()", "env.BUILD_BUDGET_RECORD != ''", "steps.build.outputs.timed == 'true'"):
            self.assertIn(part, condition)
        self.assertIn("steps.timing.outputs.recorded == 'true'", "\n".join(budget))
        self.assertIn("          TIMING: ${{ steps.timing.outcome }}", report)
        self.assertIn("          BUDGET: ${{ steps.budget.outcome }}", report)
        # bash 3.2, macOS's, has no `mapfile`; the steps run on Linux.
        shim = ('type mapfile >/dev/null 2>&1 || mapfile() { local line; eval "$2=()"; '
                'while IFS= read -r line; do eval "$2+=(\\"\\$line\\")"; done; }\n')

        def execute(step, checkout, **env):
            return subprocess.run(["bash", "-ec", shim + step_run(step)], capture_output=True, text=True,
                                  cwd=checkout, env={**os.environ, **env})

        def text(path):
            try:
                with open(path, encoding="utf-8") as handle:
                    return handle.read()
            except FileNotFoundError:
                return ""

        with tempfile.TemporaryDirectory() as directory:
            os.mkdir(os.path.join(directory, ".github"))
            table = os.path.join(directory, ".github", "time-budgets.txt")
            environment = os.path.join(directory, "environment")
            # A commit whose table has no row for the build names no record; its job would
            # otherwise fail on the missing budget.
            for row, expected in (("fast/test-build 1 1 1\n", True), ("check/unit 1 1 1\n", False)):
                with open(table, "w", encoding="utf-8") as handle:
                    handle.write(row)
                if os.path.exists(environment):
                    os.unlink(environment)
                done = execute(recorder, directory, RUNNER_TEMP=directory, GITHUB_ENV=environment)
                self.assertEqual(done.returncode, 0, done.stderr)
                self.assertEqual(text(environment), f"BUILD_BUDGET_RECORD={directory}/time-budget-overruns.txt\n"
                                 if expected else "")
            if os.path.exists(environment):
                os.unlink(environment)
            done = execute(recorder, root, RUNNER_TEMP=directory, GITHUB_ENV=environment)
            self.assertEqual(done.returncode, 0, done.stderr)
            self.assertIn("BUILD_BUDGET_RECORD=", text(environment), "the repository's table has no row for the build")

            with open(os.path.join(directory, ".github", "run-check.pl"), "w", encoding="utf-8") as handle:
                handle.write("print \"@ARGV\\n\";\n")
            script = os.path.join(directory, "selector.sh")
            with open(script, "w", encoding="utf-8") as handle:
                handle.write('case $1 in\n'
                             '    select) [ "$SELECTION" != broken ] || exit 1; printf "%b" "$SELECTION" ;;\n'
                             '    cargo-args) echo --profile=gate ;;\n'
                             'esac\n')
            outputs = os.path.join(directory, "outputs")
            for selection, status, expected in (
                    ("--lib\\n--test=corpus\\n", 0, "unit=--lib --test=corpus\ntimed=true\n"),
                    ("", 0, ""),
                    ("broken", 1, "")):
                with self.subTest(selection=selection):
                    if os.path.exists(outputs):
                        os.unlink(outputs)
                    done = execute(build, directory, RUNNER_TEMP=directory, FAST_SCRIPT=script,
                                   SELECTION=selection, GITHUB_OUTPUT=outputs)
                    self.assertEqual(done.returncode, status, done.stdout + done.stderr)
                    self.assertEqual(text(outputs), expected)
                    self.assertEqual("fast/test-build cargo test" in done.stdout, bool(expected))

            record = os.path.join(directory, "time-budget-overruns.txt")
            with open(record + ".stages", "w", encoding="utf-8") as handle:
                handle.write("fast/test-build\t93.500\t305\n")
            done = execute(publisher, root, RUNNER_TEMP=directory, BUILD_BUDGET_RECORD=record,
                           FAST_JUNIT=os.path.join(root, ".github", "junit.py"), STAGE="success",
                           UNIT="--lib --test=corpus", GITHUB_OUTPUT=outputs, RUNNER_ENVIRONMENT="")
            self.assertEqual(done.returncode, 0, done.stderr)
            for kind, column, value in (("seconds", "seconds", "93.500"), ("budgets", "budget", "305")):
                with open(os.path.join(directory, "junit", "tests", f"tests.{kind}.csv"), encoding="utf-8") as handle:
                    self.assertEqual(list(csv.reader(handle)), [
                        ["command", "step", "unit", column],
                        ["tests", "fast/test-build", "--lib --test=corpus", value]])
            # A selection of one program is one flag, which the step must hand over as the unit's
            # value: the library, a binary, and the corpus test each take that form.
            for unit in ("--lib", "--bin=whitefootc", "--test=corpus"):
                with self.subTest(unit=unit):
                    done = execute(publisher, root, RUNNER_TEMP=directory, BUILD_BUDGET_RECORD=record,
                                   FAST_JUNIT=os.path.join(root, ".github", "junit.py"), STAGE="success",
                                   UNIT=unit, GITHUB_OUTPUT=outputs, RUNNER_ENVIRONMENT="")
                    self.assertEqual(done.returncode, 0, done.stderr)
                    for kind, column, value in (("seconds", "seconds", "93.500"), ("budgets", "budget", "305")):
                        path = os.path.join(directory, "junit", "tests", f"tests.{kind}.csv")
                        with open(path, encoding="utf-8") as handle:
                            self.assertEqual(list(csv.reader(handle)), [
                                ["command", "step", "unit", column],
                                ["tests", "fast/test-build", unit, value]])

    def test_fast_static_and_runtime_upload_their_stage_times_with_junit(self):
        # The engine reads the seconds of a fast check's stages from the CSV files its job
        # uploads; static and runtime wrote none, so `timed_steps` had no row for them.
        with open(os.path.join(WORKFLOWS, "fast.yml"), encoding="utf-8") as handle:
            workflow = handle.read()
        root = os.path.dirname(os.path.dirname(WORKFLOWS))
        git_dir = subprocess.run(["git", "rev-parse", "--absolute-git-dir"], capture_output=True, text=True,
                                 check=True, cwd=root).stdout.strip()
        for job in ("static", "runtime", "proof"):
            with self.subTest(job=job):
                [steps] = results_job_steps(workflow, job)
                heads = [step[0].strip() for step in steps]
                [publisher] = [step for step in steps if step[0].strip() == "- name: Write the stage seconds"]
                [budget_step] = [step for step in steps
                                 if step[0].strip() == f"- name: Hold the {job} stages to their budgets"]
                [report_step] = [step for step in steps if step[0].strip() == "- name: Name the results"]
                self.assertLess(steps.index(publisher), steps.index(budget_step))
                self.assertLess(steps.index(budget_step), steps.index(report_step))
                self.assertIn("          TIMING: ${{ steps.timing.outcome }}", report_step)
                self.assertIn("          BUDGET: ${{ steps.budget.outcome }}", report_step)
                self.assertIn("steps.timing.outputs.recorded == 'true'", "\n".join(budget_step))
                # The record is named before the stage runs, or run-check.pl writes no stage line.
                [recorder] = [step for step in steps if step[0].strip() == "- name: Name the time-budget record"]
                self.assertLess(steps.index(recorder),
                                steps.index(next(step for step in steps if "        id: stage" in step)))
                # The reading of the records, and the choice to skip a commit that cannot record,
                # are written once, in junit.py: the step only names the stage.
                script = step_run(publisher)
                self.assertIn(f"stages --when-supported --command {job} --job {job} --unit={job}", script)
                self.assertNotIn(".stages", script)
                self.assertTrue([step for step in steps if f"          name: junit-{job}" in step], heads)

                if job == "proof":
                    # Its step runs in test_fast_proof_uploads_its_stage_times_with_junit.
                    continue
                with tempfile.TemporaryDirectory() as directory:
                    record = os.path.join(directory, "time-budget-overruns.txt")
                    with open(record + ".stages", "w", encoding="utf-8") as handle:
                        handle.write("repository-invariants\t31.250\t35\ncompiler/lint\t40.000\t80\n")
                    done = subprocess.run(
                        ["bash", "-ec", script], capture_output=True, text=True, cwd=root,
                        env={**os.environ, "RUNNER_TEMP": directory, "GITHUB_SHA": "HEAD", "GIT_DIR": git_dir,
                             "GITHUB_OUTPUT": os.path.join(directory, "outputs"), "STAGE": "success",
                             "WHITEFOOT_TIME_BUDGET_RECORD": record})
                    self.assertEqual(done.returncode, 0, done.stderr)
                    with open(os.path.join(directory, "junit", job, f"{job}.seconds.csv"), encoding="utf-8") as handle:
                        self.assertEqual(list(csv.reader(handle)), [
                            ["command", "step", "unit", "seconds"],
                            [job, "repository-invariants", job, "31.250"],
                            [job, "compiler/lint", job, "40.000"]])
                    with open(os.path.join(directory, "junit", job, f"{job}.budgets.csv"), encoding="utf-8") as handle:
                        self.assertEqual([row[1:] for row in csv.reader(handle)][1:],
                                         [["repository-invariants", job, "35"], ["compiler/lint", job, "80"]])
                    with open(os.path.join(directory, "outputs"), encoding="utf-8") as handle:
                        self.assertEqual(handle.read(), "recorded=true\n")

    def test_stages_when_supported_reads_no_record_of_a_commit_that_writes_none(self):
        # The same decision, on `main` itself, for the three records a job can name.
        with tempfile.TemporaryDirectory() as directory, patch.dict(os.environ, {"GITHUB_OUTPUT": os.path.join(directory, "out")}):
            record = os.path.join(directory, "record")
            out = os.path.join(directory, "junit")
            command = ["stages", "--when-supported", "--command", "c", "--job", "j", "--unit", "u",
                       "--out-dir", out, "--record", record, "--require-records"]
            here = os.getcwd()
            try:
                os.chdir(directory)
                self.assertFalse(records_supported([record]))
                self.assertEqual(main(command), 0)
                self.assertFalse(os.path.exists(out) or os.path.exists(os.path.join(directory, "out")))
                os.makedirs(".github")
                with open(os.path.join(".github", "run-check.pl"), "w", encoding="utf-8") as handle:
                    handle.write("print $stages; # appends .stages\n")
                self.assertTrue(records_supported([record]))
                with redirect_stderr(io.StringIO()) as shown:
                    self.assertEqual(main(command), 1)
                self.assertIn("stage timing collection failed", shown.getvalue())
                os.unlink(os.path.join(".github", "run-check.pl"))
                os.mkdir(record + ".pending")
                self.assertTrue(records_supported([record]))
                os.rmdir(record + ".pending")
                with open(record + ".stages", "w", encoding="utf-8") as handle:
                    handle.write("repository-invariants\t31.250\t35\n")
                self.assertEqual(main(command), 0)
                with open(os.path.join(out, "j", "c.seconds.csv"), encoding="utf-8") as handle:
                    self.assertEqual(list(csv.reader(handle))[1:], [["c", "repository-invariants", "u", "31.250"]])
            finally:
                os.chdir(here)

    def test_every_results_job_writes_its_xml_without_fetching_the_repository(self):
        # The job `Test results` of a workflow says how each other job ended.
        # It reads no file of the repository: a checkout of one needs github.com,
        # and a runner that cannot reach it stalls the job to its time limit
        # with no job of the run failed, as run 49665386792 of io-hosts.yml did.
        found = {}
        for name in sorted(os.listdir(WORKFLOWS)):
            if name.endswith(".yml"):
                with open(os.path.join(WORKFLOWS, name), encoding="utf-8") as handle:
                    for steps in results_job_steps(handle.read()):
                        found[name] = steps
        self.assertTrue({"io-hosts.yml", "sanitizers.yml", "proof.yml", "design-readiness.yml",
                         "map-sanitizers.yml"} <= set(found), sorted(found))
        runs = {}
        for name, steps in found.items():
            heads = [step[0].strip() for step in steps]
            expected = ["- name: Name the results"]
            if name != "design-readiness.yml":
                expected += ["- name: Check the stage files"]
                self.assertIn("gh api --paginate --slurp", "\n".join(steps[1]))
                self.assertIn("sort_by(.created_at)", "\n".join(steps[1]))
                self.assertIn("jobs?filter=latest", "\n".join(steps[1]))
                self.assertNotIn("gh run download", "\n".join(steps[1]))
            expected += ["- uses: actions/upload-artifact@v7"] * 2
            self.assertEqual(heads, expected, name)
            results_upload = "\n".join(steps[-2])
            self.assertIn("name: test-results", results_upload)
            self.assertIn("path: ${{ runner.temp }}/junit", results_upload)
            if name != "design-readiness.yml":
                self.assertIn("if-no-files-found: error", results_upload)
            self.assert_batch_receipt_upload(steps[-1])
            runs[name] = step_run(steps[0])
            self.assertTrue(runs[name], name + " has no run text in its named step")
        self.assertEqual(len(set(runs.values())), 1, "the named steps differ between workflows")
        needs = NEEDS_SAMPLE
        temp = tempfile.mkdtemp()
        subprocess.run(["sh", "-c", next(iter(runs.values()))], check=True,
                       env={**os.environ, "NEEDS": json.dumps(needs), "RUNNER_TEMP": temp, "LOT_CHECK": ""})
        receipt_path = os.path.join(temp, "lot-check.json")
        self.assertFalse(os.path.exists(receipt_path))
        with open(os.path.join(temp, "junit", "Test results.xml"), encoding="utf-8") as handle:
            text = handle.read()
        suites = {each.get("name"): each for each in ET.fromstring(text).iter("testsuite")}
        self.assertEqual(list(suites), list(needs))
        self.assertEqual([name for name, each in suites.items() if each.find("error") is None],
                         ["scope", "reason"])
        failed = "the job {} ended in {}; the run's list of jobs says which step"
        for name, result in [("completion-linux", "failure"), ("completion-windows", "cancelled"),
                             ("sanitized", "unknown"), ("odd", "unknown")]:
            self.assertEqual(suites[name].find("error").get("message"), failed.format(name, result))
        self.assertEqual(text, NEEDS_XML)
        # A failed job's `note` output leads its error.
        noted = {"proof": {"result": "failure", "outputs": {"note": "lack of memory: <stopped>"}},
                 "passed": {"result": "success", "outputs": {"note": "not shown"}}}
        subprocess.run(["sh", "-c", next(iter(runs.values()))], check=True,
                       env={**os.environ, "NEEDS": json.dumps(noted), "RUNNER_TEMP": temp, "LOT_CHECK": ""})
        with open(os.path.join(temp, "junit", "Test results.xml"), encoding="utf-8") as handle:
            root = ET.fromstring(handle.read())
        self.assertEqual([error.get("message") for error in root.iter("error")],
                         ["lack of memory: <stopped>\n" + failed.format("proof", "failure")])
        # A failed job whose compiler rejected the code says so; a cancelled
        # one does not, and neither does a job with no such output.
        rejected = {"proof": {"result": "failure", "outputs": {"recurs": "true"}},
                    "stopped": {"result": "cancelled", "outputs": {"recurs": "true"}},
                    "other": {"result": "failure", "outputs": {}}}
        subprocess.run(["sh", "-c", next(iter(runs.values()))], check=True,
                       env={**os.environ, "NEEDS": json.dumps(rejected), "RUNNER_TEMP": temp, "LOT_CHECK": ""})
        with open(os.path.join(temp, "junit", "Test results.xml"), encoding="utf-8") as handle:
            root = ET.fromstring(handle.read())
        self.assertEqual({suite.get("name"): suite.find("error").get("type") for suite in root.iter("testsuite")},
                         {"proof": "recurs", "stopped": None, "other": None})
        receipt = {"commit": "a" * 40, "sha256": "b" * 64, "workflow": "proof.yml", "run": 23}
        subprocess.run(["sh", "-c", next(iter(runs.values()))], check=True,
                       env={**os.environ, "NEEDS": json.dumps(needs), "RUNNER_TEMP": temp,
                            "LOT_CHECK": json.dumps(receipt), "GITHUB_RUN_ATTEMPT": "3"})
        with open(receipt_path, encoding="utf-8") as handle:
            self.assertEqual(json.load(handle), {**receipt, "attempt": 3})
        with open(os.path.join(temp, "junit", "Test results.xml"), encoding="utf-8") as handle:
            self.assertEqual(handle.read(), NEEDS_XML)

    def test_gate_uploads_the_receipt_separately_from_merged_results(self):
        with open(os.path.join(WORKFLOWS, "gate.yml"), encoding="utf-8") as handle:
            [steps] = results_job_steps(handle.read(), "Gate on both platforms")
        [merged] = [step for step in steps if step[0].strip() == "- uses: actions/upload-artifact@v7"
                    and "name: test-results" in "\n".join(step)]
        self.assertIn("path: ${{ runner.temp }}/collected", "\n".join(merged))
        save, upload = steps[-2:]
        self.assertEqual(save[0].strip(), "- name: Save the checked batch")
        self.assert_batch_receipt_upload(upload)
        receipt = {"commit": "a" * 40, "sha256": "b" * 64, "workflow": "gate.yml", "run": 23}
        with tempfile.TemporaryDirectory() as directory:
            command = ["sh", "-ec", step_run(save)]
            env = {**os.environ, "RUNNER_TEMP": directory, "GITHUB_RUN_ATTEMPT": "3"}
            self.assertNotEqual(subprocess.run(command, env={**env, "LOT_CHECK": ""}).returncode, 0)
            subprocess.run(command, check=True, env={**env, "LOT_CHECK": json.dumps(receipt)})
            with open(os.path.join(directory, "lot-check.json"), encoding="utf-8") as handle:
                self.assertEqual(json.load(handle), {**receipt, "attempt": 3})

    def stage_files(self, lines_by_record, command="gate", unit="unit-part-1 (ubuntu-24.04)"):
        directory = tempfile.mkdtemp()
        records = []
        for index, lines in enumerate(lines_by_record):
            record = os.path.join(directory, "record%d" % index)
            if lines is not None:
                with open(record + ".stages", "w", encoding="utf-8") as handle:
                    handle.write("".join(line + "\n" for line in lines))
            records.append(record)
        out = os.path.join(directory, "out")
        write_stages(command, unit, unit, out, records)
        return os.path.join(out, unit)

    def test_stages_write_the_seconds_and_the_budgets_the_engine_reads(self):
        out = self.stage_files([["compiler/lint\t12.500\t120", "check/unit\t70.000\t", "compiler/lint\t11.000\t100"],
                                None, ["windows-corpus\t3.250\t60"]])
        self.assertEqual(sorted(os.listdir(out)),
                         ["gate.budgets.csv", "gate.seconds.csv"])
        with open(os.path.join(out, "gate.seconds.csv"), encoding="utf-8") as handle:
            seconds = handle.read()
        unit = "unit-part-1 (ubuntu-24.04)"
        self.assertEqual(seconds, "command,step,unit,seconds\n"
                         "gate,compiler/lint,%s,12.500\ngate,check/unit,%s,70.000\n"
                         "gate,compiler/lint,%s,11.000\ngate,windows-corpus,%s,3.250\n" % ((unit,) * 4))
        # One budget a stage, the last of a label that ran twice, none for a
        # stage without one: the engine refuses an artifact that gives a step
        # two budgets.
        with open(os.path.join(out, "gate.budgets.csv"), encoding="utf-8") as handle:
            budgets = handle.read()
        self.assertEqual(budgets, "command,step,unit,budget\ngate,compiler/lint,%s,100\n"
                         "gate,windows-corpus,%s,60\n" % (unit, unit))

    def test_stage_artifact_directory_names_the_github_job(self):
        with tempfile.TemporaryDirectory() as directory:
            record = os.path.join(directory, "record")
            with open(record + ".stages", "w", encoding="utf-8") as handle:
                handle.write("conformance\t1.000\t5\n")
            out = os.path.join(directory, "artifact")
            job = "asan conformance 1 of 3"
            unit = "asan conformance 1/3"
            run = subprocess.run([sys.executable, "-B", __file__, "stages", "--command", "sanitizers",
                                  "--job", job, "--unit", unit, "--out-dir", out, "--record", record],
                                 capture_output=True, text=True)
            self.assertEqual(run.returncode, 0, run.stderr)
            self.assertEqual(os.listdir(out), [job])
            with open(os.path.join(out, job, "sanitizers.seconds.csv"), encoding="utf-8") as handle:
                self.assertEqual(handle.read(), f"command,step,unit,seconds\nsanitizers,conformance,{unit},1.000\n")

    def test_stages_without_a_budget_or_a_record_write_a_header_only_seconds_file(self):
        out = self.stage_files([["compiler/lint\t1.000\t"]])
        self.assertEqual(os.listdir(out), ["gate.seconds.csv"])
        out = self.stage_files([None, None])
        with open(os.path.join(out, "gate.seconds.csv"), encoding="utf-8") as handle:
            self.assertEqual(handle.read(), "command,step,unit,seconds\n")
        self.assertEqual(len(os.listdir(out)), 1)

    def test_a_unit_with_a_comma_is_quoted_and_a_stage_line_that_is_none_is_refused(self):
        out = self.stage_files([["a\t1.000\t5"]], unit="x, y")
        with open(os.path.join(out, "gate.budgets.csv"), encoding="utf-8") as handle:
            self.assertEqual(handle.read(), 'command,step,unit,budget\ngate,a,"x, y",5\n')
        for bad in ("only-a-label", "a\tsoon\t5", "a\t1.000\tlater", "\t1.000\t5"):
            with self.assertRaises(ValueError, msg=bad):
                self.stage_files([[bad]])

    def test_the_stages_command_writes_into_the_directory_it_is_given(self):
        directory = tempfile.mkdtemp()
        with open(os.path.join(directory, "record.stages"), "w", encoding="utf-8") as handle:
            handle.write("compiler/lint\t2.000\t30\n")
        out = os.path.join(directory, "junit")
        self.assertEqual(main(["stages", "--command", "sanitizers", "--job", "asan", "--unit", "asan", "--out-dir", out,
                               "--record", os.path.join(directory, "record")]), 0)
        self.assertEqual(sorted(os.listdir(os.path.join(out, "asan"))), ["sanitizers.budgets.csv", "sanitizers.seconds.csv"])

    def test_missing_machine_information_keeps_the_timing_files(self):
        version = "20261216.42.0"
        cases = (
            ("missing image version", "", True, None, "ImageVersion"),
            ("failed CPU probe", version, True, subprocess.CalledProcessError(1, "pwsh"), "pwsh"),
            ("conflicting CPU models", version, True, "Model A\nModel B\n4\n", "expected one CPU model"),
            ("no stage rows", version, False, None, ""),
        )
        for case, image_version, has_stage, response, message in cases:
            with self.subTest(case), tempfile.TemporaryDirectory() as directory:
                record = os.path.join(directory, "record")
                if has_stage:
                    with open(record + ".stages", "w", encoding="utf-8") as handle:
                        handle.write("test/example\t1.000\t10\n")
                out = os.path.join(directory, "out")
                env = {"RUNNER_ENVIRONMENT": "github-hosted", "RUNNER_ARCH": "X64",
                       "ImageOS": "win25", "ImageVersion": image_version}
                error = io.StringIO()
                with (patch.dict(os.environ, env), patch.object(sys, "platform", "win32"),
                      patch.object(subprocess, "check_output", side_effect=[response]) as probe,
                      redirect_stderr(error)):
                    self.assertEqual(main(["stages", "--command", "gate", "--job", "job", "--unit", "unit",
                                           "--out-dir", out, "--record", record]), 0)
                self.assertEqual(probe.called, response is not None)
                files = {"gate.seconds.csv": "command,step,unit,seconds\n"}
                if has_stage:
                    files["gate.seconds.csv"] += "gate,test/example,unit,1.000\n"
                    files["gate.budgets.csv"] = "command,step,unit,budget\ngate,test/example,unit,10\n"
                job_dir = os.path.join(out, "job")
                self.assertEqual(set(os.listdir(job_dir)), set(files))
                for name, expected in files.items():
                    with open(os.path.join(job_dir, name), encoding="utf-8") as handle:
                        self.assertEqual(handle.read(), expected)
                if message:
                    self.assertIn(message, error.getvalue())
                else:
                    self.assertEqual(error.getvalue(), "")

    def test_a_successful_job_requires_every_stage_record(self):
        with tempfile.TemporaryDirectory() as directory:
            record = os.path.join(directory, "record")
            chain = record + ".native"
            out = os.path.join(directory, "out")
            with open(record + ".stages", "w", encoding="utf-8") as handle:
                handle.write("within\t1.000\t5\n")
            command = [sys.executable, "-B", __file__, "stages", "--command", "io-hosts", "--job", "windows", "--unit", "windows",
                       "--out-dir", out, "--record", record, "--record", chain, "--require-records"]
            for lines in (None, "", "within\t1.000\t\n"):
                if lines is not None:
                    with open(chain + ".stages", "w", encoding="utf-8") as handle:
                        handle.write(lines)
                run = subprocess.run(command, capture_output=True, text=True)
                self.assertEqual(run.returncode, 1, run.stderr)
                self.assertIn("stage timing collection failed", run.stderr)
                self.assertIn(chain + ".stages", run.stderr)
            with open(chain + ".stages", "w", encoding="utf-8") as handle:
                handle.write("native\t1.000\t5\n")
            subprocess.run(command, check=True)
            self.assertEqual(sorted(os.listdir(os.path.join(out, "windows"))), ["io-hosts.budgets.csv", "io-hosts.seconds.csv"])

    def stage_tools(self, directory, listings=(), artifacts=(), jobs=None, job_listings=None):
        """Fake `gh` and `sleep` first on PATH for a step that waits for artifacts.

        `artifacts` maps a key to either a list of (job directory, command)
        pairs, an artifact of that name with the two stage files of each, or
        to a dict that sets `name`, `id`, `created_at`, `expired` and `files`
        (member path to text) itself. The run's list at the n-th call is
        `listings[n]`, keys of `artifacts`, one artifact to a page (the last
        listing repeats; none at all lists nothing; a `None` listing is a
        call that fails with HTTP 502, for the calls that read pages);
        `gh api .../zip` serves an artifact's files as a ZIP. A key with no artifact lists as a bare name,
        which is all fast.yml's step reads. `sleep` records its argument and
        does not wait. Returns the environment to run the step with and the
        directory that records the calls. `job_listings` is the run's jobs at the
        n-th call of the jobs listing, a list of job dicts (the last repeats; a
        `None` is a call that fails with HTTP 502); `jobs` is the raw reply."""
        tools = os.path.join(directory, "tools")
        state = os.path.join(directory, "gh-state")
        os.makedirs(tools)
        os.makedirs(state)
        specs = {}
        for index, (key, value) in enumerate(dict(artifacts).items()):
            if isinstance(value, dict):
                specs[key] = {"name": key, "id": 1000 + index, "created_at": "2026-12-16T12:00:00Z",
                              "expired": False, **value}
            else:
                files = {f"{job}/{command}.{kind}.csv": f"{kind}\n" for job, command in value
                         for kind in ("seconds", "budgets")}
                specs[key] = {"name": key, "id": 1000 + index, "created_at": "2026-12-16T12:00:00Z",
                              "expired": False, "files": files}
        def entry(key):
            return specs.get(key, {"name": key, "id": 0, "created_at": "", "expired": False})

        def count(prefix, total):
            with open(os.path.join(state, prefix + "-count"), "w", encoding="utf-8") as handle:
                handle.write(f"{total}\n")

        # The run's artifact list at the n-th call, one artifact to a page as the
        # real listing pages, so a step must join the pages; None is a call that
        # fails with HTTP 502. No listing at all lists nothing.
        for number, keys in enumerate(listings or [[]]):
            if keys is None:
                open(os.path.join(state, f"listing-{number}.fail"), "w").close()
                continue
            pages = [{"artifacts": [{name: value for name, value in entry(key).items() if name != "files"}]}
                     for key in keys]
            with open(os.path.join(state, f"listing-{number}.json"), "w", encoding="utf-8") as handle:
                handle.write(json.dumps(pages) + "\n")
            with open(os.path.join(state, f"names-{number}"), "w", encoding="utf-8") as handle:
                handle.write("\n".join(entry(key)["name"] for key in keys) + "\n")
        count("listing", len(listings) or 1)
        # An artifact's files as the ZIP `gh api .../zip` serves; the first artifact
        # of an ID serves it, and one marked gone or with no files is a 404.
        import zipfile
        for spec in specs.values():
            path = os.path.join(state, f"zip-{spec['id']}")
            if spec.get("gone") or "files" not in spec or os.path.exists(path):
                continue
            with zipfile.ZipFile(path, "w") as archive:
                for member, content in spec["files"].items():
                    archive.writestr(member, content)
        if jobs is not None:
            with open(os.path.join(state, "jobs.json"), "w", encoding="utf-8") as handle:
                json.dump(jobs, handle)
        if job_listings is not None:
            # The run's jobs at the n-th call (the last repeats; None fails with HTTP 502).
            for number, listed in enumerate(job_listings):
                if listed is None:
                    open(os.path.join(state, f"jobs-{number}.fail"), "w").close()
                    continue
                with open(os.path.join(state, f"jobs-{number}.json"), "w", encoding="utf-8") as handle:
                    handle.write(json.dumps([{"total_count": len(listed), "jobs": listed}]) + "\n")
            count("jobs", len(job_listings))
        gh = os.path.join(tools, "gh")
        with open(gh, "w", encoding="utf-8") as handle:
            handle.write(FAKE_GH)
        sleep = os.path.join(tools, "sleep")
        with open(sleep, "w", encoding="utf-8") as handle:
            handle.write('#!/bin/sh\necho "$1" >> "$FAKE_STATE/sleeps"\n')
        os.chmod(gh, 0o755)
        os.chmod(sleep, 0o755)
        return {"PATH": tools + os.pathsep + os.environ["PATH"], "FAKE_STATE": state}, state

    @staticmethod
    def stage_jobs(names, started="2026-12-16T11:00:00Z"):
        """The run's jobs as the jobs listing gives them, each started at `started`
        (earlier than the default creation time of `stage_tools`' artifacts)."""
        return [{"name": name, "started_at": started, "conclusion": "success"} for name in names]

    def proof_jobs(self):
        with open(os.path.join(WORKFLOWS, "proof.yml"), encoding="utf-8") as handle:
            body = handle.read().split("\njobs:\n", 1)[1]
        parts = re.split(r"^  ([A-Za-z0-9_-]+):\n", body, flags=re.M)
        return dict(zip(parts[1::2], parts[2::2]))

    LEAN_LOG = ("✖ [3/9] Building Whitefoot.Value (2.1s)\n"
                "trace: .> LEAN_PATH=x lean Value.lean\n"
                "error: Whitefoot/Value.lean:6:2: type mismatch\n"
                "  rfl\n"
                "warning: Whitefoot/Value.lean:9:0: unused variable `x`\n"
                "error: Whitefoot/Value.lean:9:0: unknown identifier 'y'\n"
                "error: Lean exited with code 1\n"
                "Some required targets logged failures:\n"
                "- Whitefoot.Value\n"
                "error: build failed\n")
    LEAN_SOURCE = ("import Whitefoot.Base\n\ndef first : Nat := 0\n\n"
                   "@[simp] theorem Value.same (x : Nat) : x = x := by\n  rfl\n\n"
                   "-- an instance with no name\n"
                   "instance : Inhabited Nat := y\n")

    def test_a_line_of_another_command_is_given_no_declaration(self):
        source = ("theorem first : True := trivial\n\n"
                  "open Missing\n"
                  "variable {a : Missing}\n"
                  "set_option maxHeartbeats 0\n"
                  "kernel_rfl second : True\n"
                  "/-- Missing. -/\n"
                  "@[simp]\n"
                  "def third : Nat → Nat\n"
                  "| 0 => missing\n"
                  "| n+1 => third n\n"
                  "termination_by n => n\n"
                  "decreasing_by missing\n"
                  "where\n"
                  "  helper := missing\n")
        directory = tempfile.mkdtemp()
        self.addCleanup(shutil.rmtree, directory)
        path = os.path.join(directory, "Value.lean")
        with open(path, "w", encoding="utf-8") as handle:
            handle.write(source)
        self.assertEqual([lean_declaration(path, line) for line in (1, 3, 4, 5, 6, 7, 8)], ["first"] + [None] * 6)
        self.assertEqual([lean_declaration(path, line) for line in (10, 12, 13, 15)], ["third"] * 4)

    def lean_part(self, log, out=None):
        directory = tempfile.mkdtemp()
        self.addCleanup(shutil.rmtree, directory)
        os.makedirs(os.path.join(directory, "proof", "Whitefoot"))
        with open(os.path.join(directory, "proof", "Whitefoot", "Value.lean"), "w", encoding="utf-8") as handle:
            handle.write(self.LEAN_SOURCE)
        out = os.path.join(directory, "out", "Lean part (3).xml")
        said = subprocess.run([sys.executable, "-B", os.path.abspath(__file__), "lean-part", "--job", "Lean part (3)",
                               "--proof", os.path.join(directory, "proof"), "--out", out, "--log", self.log(log)],
                              check=True, capture_output=True, text=True).stdout
        return said, list(ET.parse(out).getroot())

    def test_a_part_lean_rejected_lists_each_error_as_a_unit_that_recurs(self):
        said, suites = self.lean_part(self.LEAN_LOG)
        self.assertEqual(said, "rejected=true\n")
        self.assertEqual([each.get("name") for each in suites], [
            "Lean part (3): Whitefoot/Value.lean:6:2",
            "Lean part (3): Whitefoot/Value.lean:9:0",
            "Lean part (3): Whitefoot/Value.lean:9:0 #2",
        ])
        self.assertTrue(all(each.find("testcase") is None for each in suites))
        self.assertEqual([each.find("error").get("type") for each in suites], ["recurs"] * 3)
        self.assertEqual([each.find("error").text for each in suites], [
            "Whitefoot/Value.lean:6:2 (Value.same): type mismatch\n  rfl",
            "Whitefoot/Value.lean:9:0: unused variable `x`",
            "Whitefoot/Value.lean:9:0: unknown identifier 'y'",
        ])

    def test_a_part_that_failed_for_another_reason_says_nothing_recurs(self):
        for log in ("", "error: build failed\n",
                    self.LEAN_LOG + "== END proof-build-part: 900.00 s, exit 124 ==\n",
                    self.LEAN_LOG + "proof-check: proof-build-part reached its memory limit of 13935 MiB: x\n",
                    self.LEAN_LOG + "error: failed to download x\n"):
            self.assertEqual(self.lean_part(log), ("", []), log)

    def test_a_failed_part_writes_its_result_with_the_workflows_script(self):
        [steps] = results_job_steps("\n  part:\n" + self.proof_jobs()["part"], "part")
        [step] = [step for step in steps if step[0].strip() == "- name: Say what Lean rejected"]
        self.assertIn("        if: ${{ failure() && inputs.call }}", step)
        directory = tempfile.mkdtemp()
        self.addCleanup(shutil.rmtree, directory)
        os.makedirs(os.path.join(directory, ".github"))
        shutil.copy(os.path.abspath(__file__), os.path.join(directory, ".github", "junit.py"))
        logs = os.path.join(directory, "temp", "proof-logs")
        os.makedirs(logs)
        with open(os.path.join(logs, "proof-build-part.log"), "w", encoding="utf-8") as handle:
            handle.write(self.LEAN_LOG)
        git = ["git", "-C", directory, "-c", "user.name=test", "-c", "user.email=test@example.invalid",
               "-c", "commit.gpgsign=false"]
        for arguments in (["init", "-q"], ["add", ".github"], ["commit", "-q", "-m", "script"]):
            subprocess.run(git + arguments, check=True)
        head = subprocess.run(git + ["rev-parse", "HEAD"], check=True, capture_output=True, text=True).stdout.strip()
        output = os.path.join(directory, "output")
        subprocess.run(["bash", "-e", "-c", step_run(step)], check=True, cwd=directory,
                       env={**os.environ, "PART": "3", "GITHUB_SHA": head, "GITHUB_OUTPUT": output,
                            "RUNNER_TEMP": os.path.join(directory, "temp")})
        with open(output, encoding="utf-8") as handle:
            self.assertEqual(handle.read(), "rejected=true\n")
        written = os.path.join(directory, "temp", "stages", "Lean part (3)", "Lean part (3).xml")
        self.assertEqual(len(list(ET.parse(written).getroot())), 3)

    def test_the_results_wait_for_the_file_of_each_failed_lean_part(self):
        judge = stage_judge(self.stage_check(("proof",)))
        directory = tempfile.mkdtemp()
        self.addCleanup(shutil.rmtree, directory)
        os.makedirs(os.path.join(directory, "junit", "Lean part (1)"))
        jobs = [{"name": "Lean part (0)", "conclusion": "success"},
                {"name": "Lean part (1)", "conclusion": "failure"},
                {"name": "Lean part (2)", "conclusion": "cancelled"},
                {"name": "Cache cleanup self-test", "conclusion": "failure"}]
        written = os.path.join(directory, "junit", "Lean part (1)", "Lean part (1).xml")

        def run(listed, prefix):
            with open(os.path.join(directory, "stage-jobs.json"), "w", encoding="utf-8") as handle:
                json.dump([{"jobs": listed}], handle)
            env = {**os.environ, "RUNNER_TEMP": directory, "STAGE_COMMAND": "proof", "STAGE_JOBS": "{}"}
            env.pop("STAGE_FAILED_JOB_FILES", None)
            if prefix:
                env["STAGE_FAILED_JOB_FILES"] = prefix
            return subprocess.run([sys.executable, "-B", "-"], input=judge, env=env, capture_output=True, text=True)

        missed = run(jobs, "Lean part (")
        self.assertEqual(missed.returncode, 1, missed.stderr)
        self.assertIn("missing Lean part (1)/Lean part (1).xml\n", missed.stderr)
        self.assertEqual(run(jobs, None).returncode, 0)
        with open(written, "w", encoding="utf-8") as handle:
            handle.write("<testsuites/>\n")
        self.assertEqual(run(jobs, "Lean part (").returncode, 0)
        unlisted = run(jobs + [{"name": "Lean part (3)", "conclusion": None}], "Lean part (")
        self.assertIn("the conclusion of Lean part (3)", unlisted.stderr)
        results = self.proof_jobs()["results"]
        self.assertIn("\n          STAGE_FAILED_JOB_FILES: 'Lean part ('\n", results)

    def test_a_rejected_part_ends_an_engines_check_without_the_last_job(self):
        # What GitHub evaluates cannot run here; a trial run showed it, and the
        # lines are held as they are.
        jobs = self.proof_jobs()
        self.assertIn("\n      rejected: ${{ steps.verdict.outputs.rejected }}\n", jobs["part"])
        self.assertIn("\n    if: ${{ !cancelled() && needs.scope.outputs.run == 'true'"
                      " && !(inputs.call && needs.part.outputs.rejected == 'true') }}\n", jobs["proof"])
        self.assertIn("\n            needs.proof.outputs.recurs || needs.part.outputs.rejected,\n", jobs["results"])
        self.assertIn("(needs.part.outputs.rejected == 'true' && '{\"result\": \"skipped\"}'"
                      " || '{\"result\": \"no run\"}')", jobs["results"])

    def stage_check(self, workflows):
        scripts = []
        for workflow in workflows:
            job = "Gate on both platforms" if workflow == "gate" else "Test results"
            with open(os.path.join(WORKFLOWS, workflow + ".yml"), encoding="utf-8") as handle:
                [steps] = results_job_steps(handle.read(), job)
            [check] = [step for step in steps if step[0].strip() == "- name: Check the stage files"]
            self.assertNotIn(".result == 'success'", next((line for line in check if "if:" in line), ""))
            scripts.append(step_run(check))
        self.assertTrue(scripts[0])
        self.assertEqual(len(set(scripts)), 1)
        return scripts[0]

    def test_gate_downloads_the_artifact_it_just_merged(self):
        import contextlib
        import hashlib
        import io
        from pathlib import Path
        import time
        from unittest.mock import patch
        import zipfile

        workflow = Path(WORKFLOWS, "gate.yml").read_text(encoding="utf-8")
        [steps] = results_job_steps(workflow, "Gate on both platforms")
        downloads = [step for step in steps if step[0].strip() == "- name: Download merged test results"]
        self.assertEqual(len(downloads), 1, "Gate needs a download step that uses its own merge output")
        [download] = downloads
        self.assertIn("          ARTIFACT_ID: ${{ steps.merge-results.outputs.artifact-id }}", download)
        self.assertIn("          ARTIFACT_DIGEST: ${{ steps.merge-results.outputs.artifact-digest }}", download)
        script = step_run(download).splitlines()
        self.assertEqual(script[0], "python3 -B - <<'PY_DOWNLOAD_RESULTS'")
        self.assertEqual(script[-1], "PY_DOWNLOAD_RESULTS")
        code = compile("\n".join(script[1:-1]), "gate.yml download step", "exec")

        paths = {"static.xml": "<testsuites/>", "static/gate.seconds.csv": "seconds\n",
                 "static/machine.csv": "cpu,architecture,vcpus,image,version\nXeon,X64,4,ubuntu24,20261216.42.0\n",
                 "static/gate.budgets.csv": "budgets\n"}
        archive = io.BytesIO()
        with zipfile.ZipFile(archive, "w") as zipped:
            for name, contents in paths.items():
                zipped.writestr(name, contents)
        good_zip = archive.getvalue()
        bad_zip = b"incomplete ZIP"
        # Change the last stored member without updating its CRC or size.
        bad_crc_zip = good_zip.replace(b"budgets\n", b"corrupt\n", 1)
        filename = "résultat.xml"
        archive = io.BytesIO()
        with zipfile.ZipFile(archive, "w") as zipped:
            zipped.writestr(filename, "<testsuites/>")
        # Preserve the ZIP headers and UTF-8 flag while corrupting the filename.
        bad_name_zip = archive.getvalue().replace(filename.encode(), b"\xff" + filename.encode()[1:])
        command = ["gh", "api", "repos/test/repo/actions/artifacts/42/zip"]
        missing = subprocess.CalledProcessError(1, command, stderr=b"gh: HTTP 404")
        timeout = subprocess.TimeoutExpired(command, 20)
        cases = (
            ("first read", [good_zip], good_zip, ""),
            ("temporary absence", [missing, good_zip], good_zip, ""),
            ("temporary timeout", [timeout, good_zip], good_zip, ""),
            ("persistent absence", [missing] * 4, good_zip, "42.*404"),
            ("wrong bytes", [bad_zip] * 4, good_zip, "42.*digest"),
            ("invalid ZIP", [bad_zip], bad_zip, "42.*ZIP"),
            ("invalid UTF-8 filename", [bad_name_zip], bad_name_zip, "42.*ZIP.*utf-8"),
            ("CRC failure after successful members", [bad_crc_zip], bad_crc_zip, "42.*ZIP.*Bad CRC-32"),
        )
        # Each failed attempt that is retried says why on stderr, which the run's
        # log shows and this test must not send to the log of the check that
        # runs it.
        causes = {"temporary absence": "gh: HTTP 404", "temporary timeout": "download timed out",
                  "persistent absence": "gh: HTTP 404", "wrong bytes": "downloaded bytes did not match the upload digest"}
        for name, answers, expected_bytes, error in cases:
            with self.subTest(name=name), tempfile.TemporaryDirectory() as directory:
                env = {"RUNNER_TEMP": directory, "GITHUB_REPOSITORY": "test/repo",
                       "GITHUB_RUN_ID": "1", "GITHUB_RUN_ATTEMPT": "2", "ARTIFACT_ID": "42",
                       "ARTIFACT_DIGEST": hashlib.sha256(expected_bytes).hexdigest()}
                responses = [subprocess.CompletedProcess(command, 0, stdout=answer) if isinstance(answer, bytes)
                             else answer for answer in answers]
                diagnostics = io.StringIO()
                with (patch.dict(os.environ, env), patch.object(subprocess, "run", side_effect=responses) as call,
                      patch.object(time, "sleep") as wait, contextlib.redirect_stdout(io.StringIO()),
                      contextlib.redirect_stderr(diagnostics)):
                    if error:
                        with self.assertRaisesRegex(SystemExit, error):
                            exec(code, {})
                    else:
                        exec(code, {})
                retried = diagnostics.getvalue().splitlines()
                self.assertEqual(len(retried), len(answers) - 1 if name in causes else 0, retried)
                for number, line in enumerate(retried, start=1):
                    self.assertEqual(line, f"test-results artifact 42: download attempt {number} failed: {causes[name]}")
                self.assertEqual(call.call_count, len(answers))
                self.assertEqual(wait.call_count, len(answers) - 1)
                for attempted in call.call_args_list:
                    self.assertEqual(attempted.args[0], command)
                    self.assertGreater(attempted.kwargs["timeout"], 0)
                result = Path(directory, "junit")
                if error:
                    self.assertFalse(result.exists())
                else:
                    self.assertEqual({path: (result / path).read_text(encoding="utf-8") for path in paths}, paths)

    def test_stage_check_distinguishes_missing_pairs_from_a_scope_skip(self):
        script = self.stage_check(("io-hosts", "proof"))
        with tempfile.TemporaryDirectory() as directory:
            out = os.path.join(directory, "junit")
            record = os.path.join(directory, "record")
            with open(record + ".stages", "w", encoding="utf-8") as handle:
                handle.write("check/example\t1.000\t10\n")
            linux = "completion-linux (ubuntu-24.04)"
            windows = "completion-windows (windows-latest)"
            write_stages("io-hosts", linux, linux, out, [record])

            tools, _ = self.stage_tools(os.path.join(directory, "fake"), job_listings=[self.stage_jobs([linux, windows])])

            def run(jobs):
                return subprocess.run(["sh", "-ec", script], capture_output=True, text=True,
                                      env={**os.environ, **tools, "RUNNER_TEMP": directory, "STAGE_COMMAND": "io-hosts",
                                           "GITHUB_RUN_ID": "1", "GITHUB_REPOSITORY": "test/repo",
                                           "STAGE_JOBS": json.dumps(dict.fromkeys(jobs, "success"))})

            self.assertEqual(run([]).returncode, 0)
            missing = run([windows])
            self.assertEqual(missing.returncode, 1, missing.stderr)
            self.assertIn(windows + "/io-hosts.seconds.csv", missing.stderr)
            write_stages("io-hosts", windows, windows, out, [record])
            self.assertEqual(run([linux, windows]).returncode, 0)
            os.unlink(os.path.join(out, windows, "io-hosts.budgets.csv"))
            partial = run([linux, windows])
            self.assertEqual(partial.returncode, 1, partial.stderr)
            self.assertIn(windows + "/io-hosts.budgets.csv", partial.stderr)

    def test_a_failed_matrix_checks_each_successful_job_even_with_another_complete_pair(self):
        scripts = {"gate": self.stage_check(("gate",)), "sanitizers": self.stage_check(("sanitizers", "map-sanitizers"))}
        scripts["map-sanitizers"] = scripts["sanitizers"]
        self.assertEqual(len({stage_judge(script) for script in scripts.values()}), 1)
        matrices = {
            "gate": (["static (ubuntu-24.04)", "unit 1 of 4 (ubuntu-24.04)", "static (macos-15)"],
                     " of abc", ""),
            "sanitizers": (["asan conformance 1 of 3", "tsan programs", "asan programs"], "", "asan |tsan "),
            "map-sanitizers": (["map sanitizers (ubuntu-24.04)", "map sanitizers (macos-15)"], "", "map sanitizers ("),
        }
        for command, (jobs, suffix, prefixes) in matrices.items():
            with self.subTest(command=command), tempfile.TemporaryDirectory() as directory:
                out = os.path.join(directory, "junit")
                record = os.path.join(directory, "record")
                with open(record + ".stages", "w", encoding="utf-8") as handle:
                    handle.write("check/example\t1.000\t10\n")
                complete, missing = jobs[0] + suffix, jobs[1] + suffix
                write_stages(command, complete, jobs[0], out, [record])
                # For the three-job matrices a failed job also supplied a full pair.
                # It cannot stand in for the successful job whose files were lost.
                outcomes = ["success", "success", "failure"] if len(jobs) == 3 else ["failure", "success"]
                if len(jobs) == 3:
                    write_stages(command, jobs[2] + suffix, jobs[2], out, [record])
                listed = [{"name": job + suffix, "conclusion": conclusion} for job, conclusion in zip(jobs, outcomes)]
                tools, state = self.stage_tools(os.path.join(directory, "fake"))
                env = {**os.environ, **tools, "RUNNER_TEMP": directory, "STAGE_COMMAND": command,
                       "GATE_JOBS": json.dumps(jobs if command == "gate" else []), "STAGE_JOB_SUFFIX": suffix,
                       "MATRIX_RESULT": "failure", "MATRIX_SIZE": str(len(jobs)), "MATRIX_JOB_PREFIXES": prefixes,
                       "GITHUB_REPOSITORY": "test/repo", "GITHUB_RUN_ID": "1"}

                def run(listing, **overrides):
                    with open(os.path.join(state, "jobs.json"), "w", encoding="utf-8") as handle:
                        json.dump([{"jobs": listing[:1]}, {"jobs": listing[1:]}], handle)
                    return subprocess.run(["sh", "-ec", scripts[command]], capture_output=True, text=True,
                                          env={**env, **overrides})

                lost = run(listed)
                self.assertEqual(lost.returncode, 1, lost.stderr)
                self.assertIn(missing + f"/{command}.seconds.csv", lost.stderr)
                write_stages(command, missing, jobs[1], out, [record])
                # A failed job may leave only the timing file or no directory.
                failed = (jobs[2] if len(jobs) == 3 else jobs[0]) + suffix
                os.unlink(os.path.join(out, failed, f"{command}.budgets.csv"))
                self.assertEqual(run(listed).returncode, 0)
                self.assertIn("job conclusions are incomplete", run(listed[:-1]).stderr)
                self.assertEqual(run([], MATRIX_RESULT="skipped").returncode, 0)
                if command == "gate":
                    self.assertIn(failed + f"/{command}.budgets.csv", run([], MATRIX_RESULT="success").stderr)

    def test_stage_files_are_awaited_until_the_run_lists_them(self):
        # A freshly uploaded artifact can be missing from the run's list for a
        # moment. The step lists again after waits of 5, 10, 20 and 40 seconds
        # and judges as before; the first pass runs under `sh -ec`, where a
        # listing of nothing must not end the step before the judge ran.
        script = self.stage_check(("io-hosts", "proof"))
        linux, windows = "completion-linux (ubuntu-24.04)", "completion-windows (windows-latest)"
        artifacts = {"stages-io-hosts-completion-linux": [(linux, "io-hosts")],
                     "stages-io-hosts-completion-windows": [(windows, "io-hosts")]}
        both = list(artifacts)
        waits = ["0", "5", "10", "20", "40"]
        cases = (
            ("listed at once", [both], 0, waits[:1], []),
            ("listed after two waits", [[], [], both], 0, waits[:3], []),
            ("one listed late", [both[:1], both], 0, waits[:2], []),
            ("never listed", [[]], 1, waits, [linux, windows]),
            ("one never listed", [both[:1]], 1, waits, [windows]),
        )
        for name, listings, status, slept, missing in cases:
            with self.subTest(name=name), tempfile.TemporaryDirectory() as directory:
                tools, state = self.stage_tools(os.path.join(directory, "fake"), listings, artifacts,
                                                job_listings=[self.stage_jobs([linux, windows])])
                run = subprocess.run(["sh", "-ec", script], capture_output=True, text=True, env={
                    **os.environ, **tools, "RUNNER_TEMP": directory, "STAGE_COMMAND": "io-hosts",
                    "GITHUB_RUN_ID": "1", "GITHUB_REPOSITORY": "test/repo",
                    "STAGE_JOBS": json.dumps({linux: "success", windows: "success"})})
                self.assertEqual(run.returncode, status, run.stderr)
                with open(os.path.join(state, "sleeps"), encoding="utf-8") as handle:
                    self.assertEqual(handle.read().split(), slept)
                if status == 0:
                    # The artifacts are put together under the one directory the results are published from.
                    for job in (linux, windows):
                        self.assertTrue(os.path.isfile(os.path.join(directory, "junit", job, "io-hosts.seconds.csv")))
                        self.assertTrue(os.path.isfile(os.path.join(directory, "junit", job, "io-hosts.budgets.csv")))
                else:
                    self.assertIn("stage timing collection failed: missing", run.stderr)
                    for job in missing:
                        self.assertIn(job + "/io-hosts.seconds.csv", run.stderr)

    def test_a_matrix_waits_until_the_run_lists_every_job_it_ran(self):
        script = self.stage_check(("sanitizers", "map-sanitizers"))
        jobs = ["asan conformance 1 of 3", "tsan programs", "asan programs"]
        artifacts = {"stages-sanitizers-" + job.replace(" ", "-"): [(job, "sanitizers")] for job in jobs}
        names = list(artifacts)
        cases = (
            ("listed late", "success", [names[:2], names], 0, ["0", "5"], ""),
            ("one never listed", "success", [names[:2]], 1, ["0", "5", "10", "20", "40"],
             "expected 3 job directories, found 2"),
            ("skipped", "skipped", [], 0, ["0"], ""),
        )
        for name, matrix, listings, status, slept, message in cases:
            with self.subTest(name=name), tempfile.TemporaryDirectory() as directory:
                tools, state = self.stage_tools(os.path.join(directory, "fake"), listings, artifacts,
                                                job_listings=[self.stage_jobs(jobs)])
                run = subprocess.run(["sh", "-ec", script], capture_output=True, text=True, env={
                    **os.environ, **tools, "RUNNER_TEMP": directory, "STAGE_COMMAND": "sanitizers",
                    "MATRIX_RESULT": matrix, "MATRIX_SIZE": "3", "MATRIX_JOB_PREFIXES": "asan |tsan ",
                    "GITHUB_RUN_ID": "1", "GITHUB_REPOSITORY": "test/repo"})
                self.assertEqual(run.returncode, status, run.stderr)
                with open(os.path.join(state, "sleeps"), encoding="utf-8") as handle:
                    self.assertEqual(handle.read().split(), slept)
                self.assertIn(message, run.stderr)

    def test_the_latest_artifact_of_a_name_is_the_one_collected(self):
        # The run's list orders artifacts by ID, which is not the order they
        # were made in: an engine rerun leaves the earlier attempt's artifact
        # with the higher ID. The step keeps the latest of each name by
        # creation time and ignores an expired artifact.
        script = self.stage_check(("io-hosts", "proof"))
        linux = "completion-linux (ubuntu-24.04)"
        name = "stages-io-hosts-completion-linux"

        def made(content, **fields):
            return {"name": name, "files": {f"{linux}/io-hosts.{kind}.csv": content for kind in ("seconds", "budgets")},
                    **fields}

        artifacts = {"earlier attempt": made("earlier\n", id=9000, created_at="2026-12-16T12:15:18Z"),
                     "later attempt": made("later\n", id=100, created_at="2026-12-16T12:15:49Z"),
                     "expired": made("expired\n", id=99999, created_at="2026-12-16T12:16:00Z", expired=True)}
        with tempfile.TemporaryDirectory() as directory:
            tools, _ = self.stage_tools(os.path.join(directory, "fake"), [list(artifacts)], artifacts,
                                        job_listings=[self.stage_jobs([linux], "2026-12-16T12:00:00Z")])
            run = subprocess.run(["sh", "-ec", script], capture_output=True, text=True, env={
                **os.environ, **tools, "RUNNER_TEMP": directory, "STAGE_COMMAND": "io-hosts",
                "GITHUB_RUN_ID": "1", "GITHUB_REPOSITORY": "test/repo",
                "STAGE_JOBS": json.dumps({linux: "success"})})
            self.assertEqual(run.returncode, 0, run.stderr)
            for kind in ("seconds", "budgets"):
                with open(os.path.join(directory, "junit", linux, f"io-hosts.{kind}.csv"), encoding="utf-8") as handle:
                    self.assertEqual(handle.read(), "later\n")

    def stage_run(self, script, directory, tools, **env):
        return subprocess.run(["sh", "-ec", script], capture_output=True, text=True, env={
            **os.environ, **tools, "RUNNER_TEMP": directory, "GITHUB_RUN_ID": "1",
            "GITHUB_REPOSITORY": "test/repo", **env})

    def read_stage_file(self, directory, job, command):
        path = os.path.join(directory, "junit", job, f"{command}.seconds.csv")
        if not os.path.exists(path):
            return None
        with open(path, encoding="utf-8") as handle:
            return handle.read()

    def test_a_rerun_takes_only_stage_artifacts_made_since_the_start_of_their_job(self):
        # An engine rerun leaves the earlier attempt's artifact of a job that
        # ran again beside its new one, and keeps the other jobs' artifacts
        # with their first start. An artifact is a result only if it was
        # made at or after the start of its job in the run's latest attempt;
        # an earlier attempt's artifact is never taken, whether or not the
        # new one is listed yet, and the new one wins whatever its ID.
        script = self.stage_check(("io-hosts", "proof"))
        linux, windows = "completion-linux (ubuntu-24.04)", "completion-windows (windows-latest)"

        def made(job, content, **fields):
            return {"name": "stages-io-hosts-" + job.split(" ")[0],
                    "files": {f"{job}/io-hosts.{kind}.csv": content for kind in ("seconds", "budgets")}, **fields}

        stale = made(linux, "earlier attempt\n", id=9000, created_at="2026-12-16T12:09:00Z")
        fresh = made(linux, "latest attempt\n", id=100, created_at="2026-12-16T12:15:49Z")
        kept = made(windows, "kept\n", id=9001, created_at="2026-12-16T12:05:00Z")
        # Another directory's name is no job of the run's list.
        other = {"name": "stages-io-hosts-other", "id": 9002, "created_at": "2026-12-16T12:15:50Z",
                 "files": {"other (x)/io-hosts.seconds.csv": "other\n"}}
        jobs = [{"name": linux, "started_at": "2026-12-16T12:15:37Z"},
                {"name": windows, "started_at": "2026-12-16T12:00:00Z"}]
        artifacts = {"stale": stale, "fresh": fresh, "kept": kept, "other": other}
        cases = (
            ("the new artifact is not listed", [["stale", "kept", "other"]], 1, ["0", "5", "10", "20", "40"],
             None, "stage timing collection failed: missing " + linux + "/io-hosts.seconds.csv"),
            ("the new artifact is listed late", [["stale", "kept", "other"], ["stale", "kept", "other", "fresh"]], 0,
             ["0", "5"], "latest attempt\n", ""),
            ("the new artifact is listed with the earlier one", [["stale", "fresh", "kept", "other"]], 0, ["0"],
             "latest attempt\n", ""),
        )
        for name, listings, status, slept, linux_text, message in cases:
            with self.subTest(name=name), tempfile.TemporaryDirectory() as directory:
                tools, state = self.stage_tools(os.path.join(directory, "fake"), listings, artifacts, job_listings=[jobs])
                run = self.stage_run(script, directory, tools, STAGE_COMMAND="io-hosts",
                                     STAGE_JOBS=json.dumps({linux: "success", windows: "success"}))
                self.assertEqual(run.returncode, status, run.stderr)
                with open(os.path.join(state, "sleeps"), encoding="utf-8") as handle:
                    self.assertEqual(handle.read().split(), slept)
                self.assertIn(message, run.stderr)
                self.assertEqual(self.read_stage_file(directory, linux, "io-hosts"), linux_text)
                self.assertEqual(self.read_stage_file(directory, windows, "io-hosts"), "kept\n")
                self.assertFalse(os.path.exists(os.path.join(directory, "junit", "other (x)")))

    def test_a_rerun_of_a_matrix_job_waits_for_its_new_stage_artifact(self):
        script = self.stage_check(("sanitizers", "map-sanitizers"))
        jobs = ["asan conformance 1 of 3", "tsan programs", "asan programs"]

        def made(job, content, **fields):
            return {"name": "stages-sanitizers-" + job.replace(" ", "-"),
                    "files": {f"{job}/sanitizers.{kind}.csv": content for kind in ("seconds", "budgets")}, **fields}

        artifacts = {"kept 1": made(jobs[0], "kept\n", id=1, created_at="2026-12-16T12:05:00Z"),
                     "kept 2": made(jobs[1], "kept\n", id=2, created_at="2026-12-16T12:06:00Z"),
                     "stale": made(jobs[2], "earlier attempt\n", id=9000, created_at="2026-12-16T12:09:00Z"),
                     "fresh": made(jobs[2], "latest attempt\n", id=100, created_at="2026-12-16T12:15:49Z")}
        listed = [{"name": job, "started_at": "2026-12-16T12:00:00Z"} for job in jobs[:2]] + \
                 [{"name": jobs[2], "started_at": "2026-12-16T12:15:37Z"}]
        base = ["kept 1", "kept 2", "stale"]
        cases = (
            ("the new artifact is not listed", [base], 1, ["0", "5", "10", "20", "40"], None,
             "expected 3 job directories, found 2"),
            ("the new artifact is listed late", [base, base + ["fresh"]], 0, ["0", "5"], "latest attempt\n", ""),
        )
        for name, listings, status, slept, text, message in cases:
            with self.subTest(name=name), tempfile.TemporaryDirectory() as directory:
                tools, state = self.stage_tools(os.path.join(directory, "fake"), listings, artifacts, job_listings=[listed])
                run = self.stage_run(script, directory, tools, STAGE_COMMAND="sanitizers", MATRIX_RESULT="success",
                                     MATRIX_SIZE="3", MATRIX_JOB_PREFIXES="asan |tsan ")
                self.assertEqual(run.returncode, status, run.stderr)
                with open(os.path.join(state, "sleeps"), encoding="utf-8") as handle:
                    self.assertEqual(handle.read().split(), slept)
                self.assertIn(message, run.stderr)
                self.assertEqual(self.read_stage_file(directory, jobs[2], "sanitizers"), text)
                self.assertEqual(self.read_stage_file(directory, jobs[0], "sanitizers"), "kept\n")

    def test_a_failed_listing_of_jobs_or_artifacts_is_not_read_as_an_empty_one(self):
        script = self.stage_check(("io-hosts", "proof"))
        linux = "completion-linux (ubuntu-24.04)"
        artifacts = {"linux": {"name": "stages-io-hosts-completion-linux", "id": 1, "created_at": "2026-12-16T12:05:00Z",
                               "files": {f"{linux}/io-hosts.{kind}.csv": "listed\n" for kind in ("seconds", "budgets")}}}
        started = [{"name": linux, "started_at": "2026-12-16T12:00:00Z"}]
        every = ["0", "5", "10", "20", "40"]
        cases = (
            ("the jobs never listed", [["linux"]], [None], 1, every, "jobs could not be listed", None),
            ("the jobs listed after a failure", [["linux"]], [None, started], 0, ["0", "5"], "", "listed\n"),
            ("the artifacts never listed", [None], [started], 1, every, "artifacts could not be listed", None),
            ("the artifacts listed after a failure", [None, ["linux"]], [started], 0, ["0", "5"], "", "listed\n"),
            ("the job has no start", [["linux"]], [[{"name": linux, "started_at": None}]], 1, every,
             "stage timing collection failed: missing", None),
        )
        for name, listings, job_listings, status, slept, message, text in cases:
            with self.subTest(name=name), tempfile.TemporaryDirectory() as directory:
                tools, state = self.stage_tools(os.path.join(directory, "fake"), listings, artifacts,
                                                job_listings=job_listings)
                run = self.stage_run(script, directory, tools, STAGE_COMMAND="io-hosts",
                                     STAGE_JOBS=json.dumps({linux: "success"}))
                self.assertEqual(run.returncode, status, run.stderr)
                with open(os.path.join(state, "sleeps"), encoding="utf-8") as handle:
                    self.assertEqual(handle.read().split(), slept)
                self.assertIn(message, run.stdout + run.stderr)
                self.assertEqual(self.read_stage_file(directory, linux, "io-hosts"), text)

    def test_the_four_stage_workflows_collect_their_artifacts_by_one_script(self):
        # The jobs that read the stage artifacts share one collection, which
        # follows the check of the stage files. It reads each artifact whole,
        # so no workflow names its jobs' artifacts a second time.
        scripts = {}
        for workflow in ("io-hosts", "proof", "sanitizers", "map-sanitizers"):
            script = self.stage_check((workflow,))
            self.assertEqual(script.count("\nPY_CHECK_STAGES\n"), 1, workflow)
            scripts[workflow] = script.split("\nPY_CHECK_STAGES\n")[1]
        self.assertEqual(len(set(scripts.values())), 1)
        [collection] = set(scripts.values())
        self.assertIn("jobs?filter=latest", collection)
        self.assertNotIn("max_by", collection)

    def collect_steps(self, workflow):
        job = "Gate on both platforms" if workflow == "gate" else "results"
        with open(os.path.join(WORKFLOWS, workflow + ".yml"), encoding="utf-8") as handle:
            [steps] = results_job_steps(handle.read(), job)
        [collect] = [step for step in steps if step[0].strip() == "- name: Collect the latest results of each job"]
        [upload] = [step for step in steps if step[0].strip() == "- uses: actions/upload-artifact@v7"
                    and "          name: test-results" in step]
        self.assertEqual(steps.index(upload), steps.index(collect) + 1, workflow)
        return collect, upload

    def test_gate_and_fast_collect_the_latest_junit_artifact_of_each_name(self):
        # `upload-artifact/merge` keeps the highest ID of a name, and an engine
        # rerun can leave the earlier attempt's artifact with the higher ID, so
        # both workflows choose by creation time themselves and upload the
        # result as an ordinary artifact.
        for workflow in ("gate", "fast"):
            with open(os.path.join(WORKFLOWS, workflow + ".yml"), encoding="utf-8") as handle:
                self.assertNotIn("upload-artifact/merge", handle.read(), workflow)
        gate_collect, gate_upload = self.collect_steps("gate")
        fast_collect, fast_upload = self.collect_steps("fast")
        script = step_run(gate_collect)
        self.assertEqual(script, step_run(fast_collect), "the collection shell differs between gate and fast")
        self.assertIn("          GH_TOKEN: ${{ github.token }}", gate_collect)
        self.assertIn("          GH_TOKEN: ${{ github.token }}", fast_collect)
        self.assertIn("for delay in 0 5 10 20 40; do", script)
        self.assertIn('startswith("junit-")', script)
        self.assertIn("max_by(.created_at)", script)
        self.assertIn("select(.expired | not)", script)
        # An artifact counts only if it was made since the start of its own job
        # in the run's latest attempt, which the run's job list gives.
        self.assertIn("/jobs?filter=latest&per_page=100", script)
        self.assertIn(".created_at >= $started[.name]", script)
        self.assertIn('.started_at // "9999"', script)
        self.assertNotIn("| jq", script, "a failed listing must not be piped into jq")
        # The Gate keeps the step id its download step reads, fails on an empty
        # artifact and tolerates a failed collection only while a group failed;
        # fast.yml tolerates every failure and an empty artifact.
        self.assertIn("        id: merge-results", gate_upload)
        self.assertIn("          if-no-files-found: error", gate_upload)
        self.assertIn("        if: ${{ !cancelled() && inputs.call }}", gate_upload)
        self.assertIn("        continue-on-error: ${{ needs.gate.result != 'success' }}", gate_upload)
        self.assertIn("        continue-on-error: ${{ needs.gate.result != 'success' }}", gate_collect)
        self.assertIn("        if: ${{ inputs.call }}", gate_collect)
        self.assertIn("          if-no-files-found: ignore", fast_upload)
        for upload in (gate_upload, fast_upload):
            self.assertIn("          path: ${{ runner.temp }}/collected", upload)
        # The Gate's download step renames its extraction to `junit`, which must not exist yet.
        self.assertNotIn("/junit", script.replace("junit-", ""))

    def test_the_collection_maps_a_job_to_its_artifact_as_the_gate_names_them(self):
        # The collection finds a job's artifact by its name: the job name
        # without the commit suffix, and its platform joined by a hyphen. The
        # Gate's two templates and the suffix of its stage check must keep that
        # relation.
        with open(os.path.join(WORKFLOWS, "gate.yml"), encoding="utf-8") as handle:
            workflow = handle.read()
        self.assertIn("    name: ${{ matrix.name }} (${{ matrix.os }})"
                      "${{ inputs.call && format(' of {0}', inputs.commit) || '' }}\n", workflow)
        self.assertIn("          name: junit-${{ matrix.name }}-${{ matrix.os }}\n", workflow)
        suffix = '" of ${{ inputs.commit }}"'
        gate_collect, _ = self.collect_steps("gate")
        self.assertIn("          STAGE_JOB_SUFFIX: " + suffix + "\n", workflow)
        self.assertIn("          JOB_SUFFIX: " + suffix, gate_collect)
        self.assertIn("          REQUIRED_JOBS: ${{ needs.gate.result == 'success' && needs.groups.outputs.jobs || '[]' }}",
                      gate_collect)
        fast_collect, _ = self.collect_steps("fast")
        self.assertIn('          JOB_SUFFIX: ""', fast_collect)
        self.assertNotIn("REQUIRED_JOBS:", "\n".join(fast_collect))

    SHA = "6244e8d8ee4f31a"

    def made_job(self, name, started, **fields):
        return {"name": name, "created_at": "2026-12-16T12:15:34Z", "started_at": started,
                "completed_at": "2026-12-16T12:20:00Z", "conclusion": "success", **fields}

    def run_collection(self, listings, artifacts, jobs=None, required=(), suffix=""):
        """Run the collection step of both workflows over the run's listings.

        `jobs` is the run's job list at each call (a list of job dicts, or
        `None` for a call that fails); by default every `junit-X` artifact has
        a job `X` that started before any artifact was made."""
        script = step_run(self.collect_steps("gate")[0])
        self.assertEqual(script, step_run(self.collect_steps("fast")[0]))
        directory = tempfile.mkdtemp()
        self.addCleanup(shutil.rmtree, directory, True)
        if jobs is None:
            names = {value.get("name", key) for key, value in artifacts.items()}
            jobs = [[self.made_job(name[len("junit-"):], "2026-12-16T11:00:00Z")
                     for name in sorted(names) if name.startswith("junit-")]]
        tools, state = self.stage_tools(os.path.join(directory, "fake"), listings, artifacts, job_listings=jobs)
        run = subprocess.run(["sh", "-ec", script], capture_output=True, text=True, env={
            **os.environ, **tools, "RUNNER_TEMP": directory, "GITHUB_RUN_ID": "1", "GITHUB_REPOSITORY": "test/repo",
            "JOB_SUFFIX": suffix, "REQUIRED_JOBS": json.dumps(list(required))})
        with open(os.path.join(state, "sleeps"), encoding="utf-8") as handle:
            slept = handle.read().split()
        collected = {}
        for root, _, names in os.walk(os.path.join(directory, "collected")):
            for name in names:
                path = os.path.join(root, name)
                with open(path, encoding="utf-8") as handle:
                    collected[os.path.relpath(path, os.path.join(directory, "collected"))] = handle.read()
        missing = os.path.join(directory, "results-missing")
        run.missing = None
        if os.path.exists(missing):
            with open(missing, encoding="utf-8") as handle:
                run.missing = handle.read().splitlines()
        return run, slept, collected

    def test_the_collection_takes_the_latest_artifact_of_each_junit_name(self):
        def made(name, content, **fields):
            return {"name": name, "files": {f"{name}.xml": content}, **fields}

        artifacts = {
            "earlier attempt": made("junit-static", "earlier\n", id=9000, created_at="2026-12-16T12:15:18Z"),
            "later attempt": {"name": "junit-static", "id": 100, "created_at": "2026-12-16T12:15:49Z",
                              "files": {"junit-static.xml": "later\n", "static/gate.seconds.csv": "seconds\n"}},
            "expired": made("junit-static", "expired\n", id=99999, created_at="2026-12-16T12:16:00Z", expired=True),
            "other": made("junit-runtime", "runtime\n", id=500, created_at="2026-12-16T12:10:00Z"),
            "stage": made("stages-gate-static", "stage\n"),
            "merged": made("test-results", "merged\n"),
        }
        # GitHub decides the order of the run's list, so the choice must hold
        # for it as listed and reversed: taking the first, the last or the
        # highest ID of a name is each wrong in one of the two.
        for name, keys in (("as listed", list(artifacts)), ("reversed", list(reversed(artifacts)))):
            with self.subTest(order=name):
                run, slept, collected = self.run_collection([keys], artifacts)
                self.assertEqual(run.returncode, 0, run.stderr)
                self.assertEqual(slept, ["0"])
                self.assertEqual(collected, {"junit-static.xml": "later\n", "static/gate.seconds.csv": "seconds\n",
                                             "junit-runtime.xml": "runtime\n"})

    def test_a_rerun_of_failed_jobs_takes_only_artifacts_made_since_the_start_of_their_job(self):
        # Run 49792958523's second attempt, and its jobs, as `filter=latest`
        # lists them: a job kept from the first attempt keeps that attempt's
        # start, before the attempt's creation, and a job run again starts after.
        suffix = f" of {self.SHA}"
        static, unit = "static (ubuntu-24.04)", "unit 1 of 4 (ubuntu-24.04)"
        jobs = [self.made_job("Select correctness groups", "2026-12-16T12:09:05Z"),
                self.made_job(static + suffix, "2026-12-16T12:09:53Z"),
                self.made_job(unit + suffix, "2026-12-16T12:15:37Z"),
                self.made_job("Gate on both platforms", "2026-12-16T12:15:37Z", conclusion=None)]
        unit_name, static_name = "junit-unit 1 of 4-ubuntu-24.04", "junit-static-ubuntu-24.04"

        def made(name, content, **fields):
            return {"name": name, "files": {f"{name}.xml": content}, **fields}

        artifacts = {"kept": made(static_name, "kept\n", id=1, created_at="2026-12-16T12:11:40Z"),
                     "stale": made(unit_name, "stale\n", id=9000, created_at="2026-12-16T12:14:41Z"),
                     "fresh": made(unit_name, "fresh\n", id=100, created_at="2026-12-16T12:16:30Z")}
        both = {static_name + ".xml": "kept\n", unit_name + ".xml": "fresh\n"}
        for order in (lambda keys: keys, lambda keys: keys[::-1]):
            with self.subTest(order=order([1, 2]) == [2, 1] and "reversed" or "as listed"):
                # The run again lists the stale artifact alone until the new one shows.
                run, slept, collected = self.run_collection(
                    [order(["kept", "stale"]), order(["kept", "stale", "fresh"])], artifacts, [jobs],
                    [static, unit], suffix)
                self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
                self.assertEqual(collected, both)
                self.assertEqual(slept, ["0", "5"])
                self.assertIsNone(run.missing)
                # Where the new artifact is listed at once, the stale one is not taken either.
                run, slept, collected = self.run_collection(
                    [order(["kept", "stale", "fresh"])], artifacts, [jobs], [static, unit], suffix)
                self.assertEqual((run.returncode, slept, collected), (0, ["0"], both), run.stdout + run.stderr)

    def test_a_required_job_with_only_a_stale_artifact_fails_the_collection_after_the_last_wait(self):
        suffix = f" of {self.SHA}"
        static, unit = "static (ubuntu-24.04)", "unit 1 of 4 (ubuntu-24.04)"
        jobs = [self.made_job(static + suffix, "2026-12-16T12:09:53Z"),
                self.made_job(unit + suffix, "2026-12-16T12:15:37Z")]
        artifacts = {
            "kept": {"name": "junit-static-ubuntu-24.04", "files": {"kept.xml": "kept\n"}, "id": 1,
                     "created_at": "2026-12-16T12:11:40Z"},
            "stale": {"name": "junit-unit 1 of 4-ubuntu-24.04", "files": {"stale.xml": "stale\n"}, "id": 2,
                      "created_at": "2026-12-16T12:14:41Z"}}
        waits = ["0", "5", "10", "20", "40"]
        run, slept, collected = self.run_collection([["kept", "stale"]], artifacts, [jobs], [static, unit], suffix)
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertEqual(slept, waits)
        # The stale artifact is not taken as a substitute, and the rest is kept.
        self.assertEqual(collected, {"kept.xml": "kept\n"})
        self.assertEqual(run.missing, [unit])
        self.assertIn("::error::", run.stdout)
        self.assertIn(unit, run.stdout)
        self.assertNotIn(static, run.stdout)
        # A job whose result is not required, because it did not succeed, does
        # not hold the step: its stale artifact is left out and nothing is waited for.
        run, slept, collected = self.run_collection([["kept", "stale"]], artifacts, [jobs], [static], suffix)
        self.assertEqual((run.returncode, slept, collected, run.missing),
                         (0, ["0"], {"kept.xml": "kept\n"}, None), run.stdout + run.stderr)
        # A job that has not started has no artifact of this attempt yet.
        queued = [jobs[0], self.made_job(unit + suffix, None, conclusion=None)]
        run, slept, collected = self.run_collection([["kept", "stale"]], artifacts, [queued], [static], suffix)
        self.assertEqual((run.returncode, slept, collected), (0, ["0"], {"kept.xml": "kept\n"}))

    def test_an_artifact_that_matches_no_job_is_waited_for_and_then_named(self):
        suffix = f" of {self.SHA}"
        static = "static (ubuntu-24.04)"
        late = {"name": "junit-late-ubuntu-24.04", "files": {"late.xml": "late\n"}, "id": 2,
                "created_at": "2026-12-16T12:30:00Z"}
        artifacts = {"kept": {"name": "junit-static-ubuntu-24.04", "files": {"kept.xml": "kept\n"}, "id": 1,
                              "created_at": "2026-12-16T12:11:40Z"}, "late": late}
        without = [self.made_job(static + suffix, "2026-12-16T12:09:53Z")]
        with_late = without + [self.made_job("late (ubuntu-24.04)" + suffix, "2026-12-16T12:09:53Z")]
        # The job list can lag behind the artifact list, as it lags behind a finished job.
        run, slept, collected = self.run_collection([["kept", "late"]], artifacts, [without, with_late], [], suffix)
        self.assertEqual((run.returncode, slept, collected), (0, ["0", "5"], {"kept.xml": "kept\n", "late.xml": "late\n"}),
                         run.stdout + run.stderr)
        run, slept, collected = self.run_collection([["kept", "late"]], artifacts, [without], [], suffix)
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertEqual(slept, ["0", "5", "10", "20", "40"])
        self.assertEqual(collected, {"kept.xml": "kept\n"})
        self.assertIn("::error::", run.stdout)
        self.assertIn("junit-late-ubuntu-24.04", run.stdout)
        self.assertEqual(run.missing, [])

    def test_the_collection_tells_a_failed_listing_from_an_empty_one(self):
        both = {"junit-a": {"files": {"a.xml": "a\n"}}, "junit-b": {"files": {"b.xml": "b\n"}}}
        names = list(both)
        waits = ["0", "5", "10", "20", "40"]
        found = {"a.xml": "a\n", "b.xml": "b\n"}
        jobs = [self.made_job(name, "2026-12-16T11:00:00Z") for name in ("a", "b")]
        # The files of an artifact that is listed but no longer exists.
        gone = {**both, "junit-ghost": {"files": {}, "gone": True, "created_at": "2026-12-16T12:00:00Z"}}
        cases = (
            ("listing fails once", [None, names], [jobs], 0, waits[:2], found, ""),
            ("job listing fails once", [names], [None, jobs], 0, waits[:2], found, ""),
            ("listing always fails", [None], [jobs], 1, waits, {}, "could not be listed"),
            ("job listing always fails", [names], [None], 1, waits, {}, "jobs could not be listed"),
            ("nothing listed", [[]], [jobs], 0, waits[:1], {}, ""),
        )
        for name, listings, job_listings, status, slept, expected, message in cases:
            with self.subTest(name=name):
                run, waited, collected = self.run_collection(listings, both, job_listings)
                self.assertEqual(run.returncode, status, run.stderr)
                self.assertEqual(waited, slept)
                self.assertEqual(collected, expected)
                self.assertIn(message, run.stdout)
        with self.subTest(name="an artifact never downloads"):
            run, waited, _ = self.run_collection(
                [names + ["junit-ghost"]], gone, [jobs + [self.made_job("ghost", "2026-12-16T11:00:00Z")]])
            self.assertEqual((run.returncode, waited), (1, waits), run.stderr)
            self.assertIn("could not be fetched", run.stdout)

    def test_the_four_results_jobs_wait_for_their_stage_files_in_the_same_way(self):
        # The jobs fetch nothing from the repository, so each carries its own
        # copy of the step; one copy must not drift from the others.
        runs = {}
        for workflow in ("io-hosts", "proof", "sanitizers", "map-sanitizers"):
            with open(os.path.join(WORKFLOWS, workflow + ".yml"), encoding="utf-8") as handle:
                text = handle.read()
            self.assertNotIn("actions/download-artifact", text, workflow)
            [steps] = results_job_steps(text)
            [check] = [step for step in steps if step[0].strip() == "- name: Check the stage files"]
            self.assertIn("          GH_TOKEN: ${{ github.token }}", check, workflow)
            script = step_run(check)
            judge = stage_judge(script)
            runs[workflow] = (script.replace(judge, ""), judge)
        self.assertEqual(len({shell for shell, _ in runs.values()}), 1, "the waiting shell differs between workflows")
        self.assertEqual(runs["io-hosts"][1], runs["proof"][1])
        self.assertEqual(runs["sanitizers"][1], runs["map-sanitizers"][1])
        self.assertEqual(runs["sanitizers"][1], stage_judge(self.stage_check(("gate",))))
        shell = runs["io-hosts"][0]
        self.assertIn("for delay in 0 5 10 20 40; do", shell)
        self.assertIn('select(.name | startswith("stages-"))', shell)
        self.assertIn("unzip -q -o", shell)

        # Listing a run's artifacts needs the read scope: the jobs that did not
        # declare it for the workflow take it on the one job that lists.
        with open(os.path.join(WORKFLOWS, "proof.yml"), encoding="utf-8") as handle:
            proof = handle.read()
        self.assertNotIn("\npermissions:", proof)
        self.assertEqual(proof.count("    permissions:\n      actions: read\n"), 1)
        self.assertLess(proof.index("  results:\n"), proof.index("    permissions:\n      actions: read\n"))
        for workflow in ("io-hosts", "sanitizers", "map-sanitizers"):
            with open(os.path.join(WORKFLOWS, workflow + ".yml"), encoding="utf-8") as handle:
                self.assertIn("\npermissions:\n  actions: read\n", handle.read(), workflow)

    def test_the_proof_cache_self_test_runs_in_a_job_of_its_own_that_the_results_need(self):
        # The self-test runs beside the build, not before it, and its failure
        # must still reach the engine, which reads what `Test results` needs.
        # Steps are found by name: a script's file name written here would make
        # the change scope audit take this file's workflows to read it.
        with open(os.path.join(WORKFLOWS, "proof.yml"), encoding="utf-8") as handle:
            body = handle.read().split("\njobs:\n", 1)[1]
        parts = re.split(r"^  ([A-Za-z0-9_-]+):\n", body, flags=re.M)
        jobs = dict(zip(parts[1::2], parts[2::2]))
        testers = [name for name, job in jobs.items() if "- name: Check cache cleanup with Lake artifacts\n" in job]
        builders = [name for name, job in jobs.items() if "- name: Lean models and proofs\n" in job]
        self.assertEqual((len(testers), len(builders)), (1, 1), (testers, builders))
        self.assertNotEqual(testers, builders, "the self-test holds up the build")
        # It runs the checked commit's scripts, so its token may only read.
        self.assertIn("\n    permissions:\n      contents: read\n    steps:\n", jobs[testers[0]])
        [needs] = re.findall(r"^    needs: \[(.*)\]$", jobs["results"], flags=re.M)
        self.assertEqual(set(needs.split(", ")), set(jobs) - {"results"})

    def test_fast_reads_a_local_action_only_where_the_checked_commit_holds_it(self):
        # fast.yml is main's file and checks out the commit asked for, so a
        # `uses: ./` reads that commit's action, which an older one lacks.
        with open(os.path.join(WORKFLOWS, "fast.yml"), encoding="utf-8") as handle:
            steps = re.split(r"\n(?=      - )", handle.read())
        local = [(action, step) for step in steps
                 for action in re.findall(r"^ +(?:- )?uses: \./(\S+)$", step, re.M)]
        self.assertTrue(local)
        for action, step in local:
            guard = "hashFiles('%s/action.yml') != ''" % action
            self.assertTrue(any(line.strip().startswith("if:") and guard in line
                                for line in step.split("\n")),
                            "%s is read without the guard %s" % (action, guard))

    def fast_results_steps(self):
        with open(os.path.join(WORKFLOWS, "fast.yml"), encoding="utf-8") as handle:
            workflow = handle.read()
        [steps] = results_job_steps(workflow, "results")
        return workflow, steps

    def test_fast_results_name_the_jobs_whose_results_are_required_and_fail_when_one_is_missing(self):
        workflow, steps = self.fast_results_steps()
        heads = [step[0].strip() for step in steps]
        self.assertEqual(heads, ["- name: Name the jobs whose results are required",
                                 "- name: Collect the latest results of each job",
                                 "- uses: actions/upload-artifact@v7",
                                 "- name: Fail when the results of a successful job are missing"])
        naming, collect, upload, failing = steps
        # The collection and its upload still publish the rest when a result is
        # missing, and only the last step, which a collection fault does not
        # reach, fails the job for a successful job's missing results.
        for step in steps:
            self.assertIn("        if: ${{ !cancelled() }}", step)
        self.assertIn("        continue-on-error: true", collect)
        self.assertIn("        continue-on-error: true", upload)
        self.assertNotIn("continue-on-error", "\n".join(failing))
        self.assertIn("    permissions:\n      actions: read\n", workflow[workflow.index("  results:\n"):])
        # `proof` answers for the two jobs before it, which keep no results.
        jobs = ["tests", "static", "runtime", "proof", "proof-start", "proof-part"]
        self.assertIn("    needs: [tests, static, runtime, proof-start, proof-part, proof]\n",
                      workflow[workflow.index("  results:\n"):])
        cases = (
            ("everything", ["success"] * 6, jobs[:4]),
            ("a Lean check of one machine", ["success"] * 5 + ["skipped"], jobs[:4]),
            ("a Lean part that failed", ["success"] * 3 + ["failure", "success", "failure"], jobs[:3]),
            ("a skipped job", ["success", "success", "skipped", "success", "success", "skipped"],
             ["tests", "static", "proof"]),
            ("a failed job", ["success", "success", "success", "failure", "success", "skipped"], jobs[:3]),
            ("a cancelled job", ["cancelled", "success", "success", "success", "success", "skipped"], jobs[1:4]),
            ("nothing succeeded", ["skipped", "failure", "skipped", "skipped", "skipped", "skipped"], []),
        )
        for name, results, required in cases:
            with self.subTest(name=name), tempfile.TemporaryDirectory() as directory:
                env_file = os.path.join(directory, "env")
                run = subprocess.run(["sh", "-ec", step_run(naming)], capture_output=True, text=True, env={
                    **os.environ, "GITHUB_ENV": env_file, "RUNNER_TEMP": directory,
                    "NEEDS": json.dumps({job: {"result": result} for job, result in zip(jobs, results)})})
                self.assertEqual(run.returncode, 0, run.stderr)
                with open(env_file, encoding="utf-8") as handle:
                    self.assertEqual(handle.read(), "REQUIRED_JOBS=" + json.dumps(required, separators=(",", ":")) + "\n")
        for missing, status in ((None, 0), ("", 0), ("proof\n", 1)):
            with self.subTest(missing=missing), tempfile.TemporaryDirectory() as directory:
                if missing is not None:
                    with open(os.path.join(directory, "results-missing"), "w", encoding="utf-8") as handle:
                        handle.write(missing)
                run = subprocess.run(["sh", "-ec", step_run(failing)], capture_output=True, text=True,
                                     env={**os.environ, "RUNNER_TEMP": directory})
                self.assertEqual(run.returncode, status, run.stderr)
                if status:
                    self.assertIn("::error::", run.stdout)
                    self.assertIn("proof", run.stdout)

    def test_fast_results_wait_for_a_result_made_since_the_start_of_every_job_that_succeeded(self):
        jobs = ["tests", "static", "runtime", "proof"]
        names = ["junit-" + job for job in jobs]
        artifacts = {name: {"name": name, "files": {f"{name}.xml": name + "\n"}, "created_at": "2026-12-16T12:00:00Z"}
                     for name in names}
        started = [self.made_job(job, "2026-12-16T11:00:00Z") for job in jobs]
        waits = ["0", "5", "10", "20", "40"]
        everything = ["success"] * 4
        cases = (
            ("listed at once", everything, [names], 0, waits[:1], names),
            ("one listed late", everything, [names[:1] + names[2:], names], 0, waits[:2], names),
            ("a successful job never listed", everything, [names[:3]], 1, waits, names[:3]),
            ("a skipped job is not waited for", ["success", "success", "skipped", "success"],
             [names[:2] + names[3:]], 0, waits[:1], names[:2] + names[3:]),
            ("a failed job is not waited for", ["success", "success", "success", "failure"],
             [names[:3]], 0, waits[:1], names[:3]),
            ("a cancelled job is not waited for", ["cancelled", "success", "success", "success"],
             [names[1:]], 0, waits[:1], names[1:]),
            ("nothing succeeded", ["skipped", "failure", "skipped", "skipped"], [[]], 0, waits[:1], []),
        )
        for name, results, listings, status, slept, taken in cases:
            with self.subTest(name=name):
                required = [job for job, result in zip(jobs, results) if result == "success"]
                run, waited, collected = self.run_collection(listings, artifacts, [started], required)
                self.assertEqual(run.returncode, status, run.stderr)
                self.assertEqual(sorted(collected), sorted(f"{taken_name}.xml" for taken_name in taken))
                self.assertEqual(waited, slept)
                if status:
                    self.assertIn("::error::", run.stdout)
                    self.assertIn("proof", run.stdout)
                    self.assertEqual(run.missing, ["proof"])
        # Results of an earlier attempt, which an engine rerun leaves under the
        # same names, do not stand for those of a job that started again.
        again = [*started[:3], self.made_job("proof", "2026-12-16T12:30:00Z")]
        replacement = {**artifacts, "proof again": {**artifacts["junit-proof"], "id": 4242,
                                                    "files": {"junit-proof.xml": "again\n"},
                                                    "created_at": "2026-12-16T12:31:00Z"}}
        for name, listings, status, slept, proof in (
                ("only the earlier attempt's result is listed", [names], 1, waits, None),
                ("the new result shows late", [names, names + ["proof again"]], 0, waits[:2], "again\n")):
            with self.subTest(name=name):
                run, waited, collected = self.run_collection(listings, replacement, [again], jobs)
                self.assertEqual(collected.get("junit-proof.xml"), proof)
                self.assertEqual((run.returncode, waited), (status, slept), run.stdout + run.stderr)
                self.assertEqual(sorted(file for file in collected if file != "junit-proof.xml"),
                                 sorted(f"{name}.xml" for name in names[:3]))

    def test_the_written_file_is_xml(self):
        import xml.etree.ElementTree as ET
        path = os.path.join(tempfile.mkdtemp(), "out", "unit (ubuntu-24.04).xml")
        log = self.log(SAMPLE.replace("assertion failed", "assertion\x07 failed"))
        write(path, job_results("unit", [log], False, [("failure", "unit")], "unit"))
        root = ET.parse(path).getroot()
        self.assertEqual(root.tag, "testsuites")
        self.assertEqual(len(root.findall("./testsuite/testcase")), 5)

    LISTED_LOG = """\
     Running unittests src/lib.rs (target/gate/deps/whitefoot-0a1b)
lexer::tests::reads_a_word: test
backend::tests::slow: test

1 tests, 0 benchmarks
     Running unittests src/bin/whitefootc.rs (target/gate/deps/whitefootc-2c3d)

0 tests, 0 benchmarks
     Running tests/corpus.rs (target/gate/deps/corpus-4e5f)
programs::a: test

1 tests, 0 benchmarks
"""

    def named(self, *names):
        return self.log("".join(name + "\n" for name in names))

    def cases(self, result):
        root = ET.fromstring("<testsuites>" + "".join(result) + "</testsuites>")
        return {case.get("name"): case for case in root.iter("testcase")}

    def test_a_stop_for_time_says_the_running_test_stopped_and_the_rest_not_run(self):
        log = self.log("  Executable unittests src/lib.rs (target/gate/deps/whitefoot-0a1b)\n"
                       "  Executable unittests src/bin/whitefootc.rs (target/gate/deps/whitefootc-2c3d)\n"
                       "  Executable tests/corpus.rs (target/gate/deps/corpus-4e5f)\n"
                       "     Running unittests src/lib.rs (target/gate/deps/whitefoot-0a1b)\n"
                       "running 2 tests\ntest lexer::tests::reads_a_word ... ok\n")
        names = ["lexer::tests::reads_a_word", "backend::tests::slow", "programs::a",
                 "conformance/some-case", "no::such::test"]
        result = job_results("tests", [log], False, [("failure", "Run the named tests")],
                             "Run the named tests", names, listed([self.log(self.LISTED_LOG)]),
                             None, 600)
        cases = self.cases(result)
        self.assertIsNone(cases["lexer::tests::reads_a_word"].find("*"))
        self.assertTrue(cases["backend::tests::slow"].find("error").get("message").startswith(STOPPED))
        for name in ("programs::a", "conformance/some-case"):
            self.assertTrue(self.skipped_message(cases[name]).startswith(NOT_RUN))
        self.assertNotIn("no::such::test", cases)
        text = "\n".join(result)
        self.assertNotIn("did not run: cargo stopped", text)
        self.assertNotIn("ended before libtest", text)
        self.assertNotIn("the step Run the named tests failed", text)

    def test_named_cases_are_tests_of_their_own(self):
        cases_log = self.log("     Running tests/corpus.rs (target/gate/deps/corpus-4e5f)\n"
                             "case conformance/nope: no case of the manifest has this id\n"
                             "case conformance/good started\ntest conformance/good ... ok\n"
                             "case conformance/bad started\ncase conformance/bad said   Fail bad want Accept\n"
                             "test conformance/bad ... FAILED\n"
                             "test conformance::adapter::the_corpus ... FAILED\n"
                             "test result: FAILED. 0 passed; 1 failed\n")
        build = self.log("  Executable tests/corpus.rs (target/gate/deps/corpus-4e5f)\n")
        result = job_results("tests", [build], False, [("failure", "Run the named tests")],
                             "Run the named tests", ["conformance/good", "conformance/bad", "conformance/nope"],
                             {}, cases_log, None)
        cases = self.cases(result)
        self.assertEqual(set(cases), {"conformance/good", "conformance/bad"})
        self.assertIn("want Accept", cases["conformance/bad"].find("failure").text)
        self.assertNotIn("<error", "\n".join(result))

    def test_a_stop_in_the_cases_stops_the_case_running(self):
        cases_log = self.log("     Running tests/corpus.rs (target/gate/deps/corpus-4e5f)\n"
                             "case conformance/one started\ntest conformance/one ... ok <1.500s>\n"
                             "case conformance/two started\n")
        result = job_results("tests", [], False, [("failure", "Run the named tests")], "Run the named tests",
                             ["conformance/one", "conformance/two", "conformance/three"], {}, cases_log, 60)
        cases = self.cases(result)
        self.assertIsNone(cases["conformance/one"].find("*"))
        self.assertTrue(cases["conformance/two"].find("error").get("message").startswith(STOPPED))
        self.assertTrue(self.skipped_message(cases["conformance/three"]).startswith(NOT_RUN))
        self.assertEqual(cases["conformance/one"].get("time"), "1.500")
        self.assertIsNone(cases["conformance/two"].get("time"))
        self.assertIsNone(cases["conformance/three"].get("time"))

    def test_a_result_line_with_its_seconds_gives_the_testcase_a_time(self):
        log = self.log("     Running unittests src/lib.rs (target/gate/deps/whitefoot-0a1b)\n"
                       "test a::fast ... ok <0.012s>\n"
                       "test a::slow ... ok <61.5s>\n"
                       "test a::broken ... FAILED <0.300s>\n"
                       "test a::waits ... ignored, needs io_uring <0.000s>\n"
                       "test a::bare ... ok\n"
                       "test a::idle ... ignored, needs io_uring\n"
                       "test result: FAILED. 3 passed; 1 failed\n")
        _, ran, _ = parse(lines_of([log], False))
        self.assertEqual(ran[0].cases, {"a::fast": "passed", "a::slow": "passed", "a::broken": "failed",
                                        "a::waits": "skipped", "a::bare": "passed",
                                        "a::idle": "skipped"})
        cases = self.cases(job_results("tests", [log], False, [], None))
        self.assertEqual(cases["a::fast"].get("time"), "0.012")
        self.assertEqual(cases["a::slow"].get("time"), "61.5")
        self.assertEqual(cases["a::broken"].get("time"), "0.300")
        self.assertEqual(cases["a::waits"].get("time"), "0.000")
        self.assertIsNone(cases["a::bare"].get("time"))
        # libtest gives an ignored test no seconds: it is a skipped test, with no time.
        self.assertIsNotNone(cases["a::idle"].find("skipped"))
        self.assertIsNone(cases["a::idle"].get("time"))

    def test_the_seconds_of_a_stamped_line_are_read(self):
        log = self.log("1.000      Running unittests src/lib.rs (target/gate/deps/whitefoot-0a1b)\n"
                       "1.100 test a::b ... ok <2.5s>\n2.000 test result: ok. 1 passed\n")
        cases = self.cases(job_results("unit", [log], True, [], None))
        self.assertEqual(cases["a::b"].get("time"), "2.5")

    def test_named_ledger_entries_are_tests_of_their_own(self):
        cases_log = self.log("     Running tests/corpus.rs (target/gate/deps/corpus-4e5f)\n"
                             "case ledger/nope: no entry of the ledger has this id\n"
                             "case ledger/good started\ntest ledger/good ... ok\n"
                             "case ledger/gap started\n"
                             "case ledger/gap said unsupported: a capability the draft lacks\n"
                             "test ledger/gap ... ignored <0.100s>\n"
                             "case ledger/bad started\ncase ledger/bad said   bad want Accept\n"
                             "test ledger/bad ... FAILED\n"
                             "case conformance/one started\ntest conformance/one ... ok\n"
                             "test conformance::adapter::ledger::the_ledger_reaches ... FAILED\n"
                             "test result: FAILED. 0 passed; 1 failed\n")
        build = self.log("  Executable tests/corpus.rs (target/gate/deps/corpus-4e5f)\n")
        names = ["ledger/good", "ledger/gap", "ledger/bad", "ledger/nope", "conformance/one"]
        result = job_results("tests", [build], False, [("failure", "Run the named tests")],
                             "Run the named tests", names, {}, cases_log, None)
        cases = self.cases(result)
        self.assertEqual(set(cases), {"ledger/good", "ledger/gap", "ledger/bad", "conformance/one"})
        self.assertIsNone(cases["ledger/good"].find("*"))
        # An entry the draft's rules cannot judge yet is skipped, and says why.
        self.assertIsNone(cases["ledger/gap"].find("failure"))
        self.assertIn("unsupported", self.skipped_message(cases["ledger/gap"]))
        self.assertIn("want Accept", cases["ledger/bad"].find("failure").text)
        self.assertNotIn("<error", "\n".join(result))

    def test_a_stop_in_the_entries_stops_the_entry_running_and_not_runs_the_rest(self):
        cases_log = self.log("     Running tests/corpus.rs (target/gate/deps/corpus-4e5f)\n"
                             "case ledger/one started\ntest ledger/one ... ok <0.250s>\n"
                             "case ledger/two started\n")
        result = job_results("tests", [], False, [("failure", "Run the named tests")], "Run the named tests",
                             ["ledger/one", "ledger/two", "ledger/three"], {}, cases_log, 60)
        cases = self.cases(result)
        self.assertIsNone(cases["ledger/one"].find("*"))
        # The time of the entry that finished stands beside the two that did not.
        self.assertEqual(cases["ledger/one"].get("time"), "0.250")
        self.assertIsNone(cases["ledger/two"].get("time"))
        self.assertIsNone(cases["ledger/three"].get("time"))
        self.assertTrue(cases["ledger/two"].find("error").get("message").startswith(STOPPED))
        self.assertTrue(self.skipped_message(cases["ledger/three"]).startswith(NOT_RUN))

    def test_named_cases_and_entries_beside_an_ordinary_test_each_have_their_own_time(self):
        ordinary = self.log("     Running unittests src/lib.rs (target/gate/deps/whitefoot-0a1b)\n"
                            "test a::b ... ok <0.500s>\ntest result: ok. 1 passed\n")
        cases_log = self.log("     Running tests/corpus.rs (target/gate/deps/corpus-4e5f)\n"
                             "case conformance/nope: no case of the manifest has this id\n"
                             "case conformance/good started\ntest conformance/good ... ok <0.842s>\n"
                             "case conformance/bad started\ncase conformance/bad said   Fail bad want Accept\n"
                             "test conformance/bad ... FAILED <0.031s>\n"
                             "case ledger/quick started\ntest ledger/quick ... ok <0.000s>\n"
                             "case ledger/gap started\n"
                             "case ledger/gap said unsupported under the draft's rules: a capability\n"
                             "test ledger/gap ... ok <0.120s>\n"
                             "case ledger/gone started\n"
                             "case ledger/gone said has no target: a removed case runs nothing\n"
                             "test ledger/gone ... ok\n"
                             "test conformance::adapter::the_corpus ... FAILED <1.100s>\n"
                             "test result: FAILED. 0 passed; 1 failed\n")
        names = ["a::b", "conformance/good", "conformance/bad", "conformance/nope",
                 "ledger/quick", "ledger/gap", "ledger/gone"]
        result = job_results("tests", [ordinary], False, [("failure", "Run the named tests")],
                             "Run the named tests", names, {}, cases_log, None,
                             [("m::walk", "walks every case")])
        cases = self.cases(result)
        self.assertEqual(set(cases), {"a::b", "conformance/good", "conformance/bad", "ledger/quick",
                                      "ledger/gap", "ledger/gone", "m::walk"})
        self.assertEqual(cases["a::b"].get("time"), "0.500")
        self.assertEqual(cases["conformance/good"].get("time"), "0.842")
        # A failed case keeps its detail and its time.
        self.assertEqual(cases["conformance/bad"].get("time"), "0.031")
        self.assertIn("want Accept", cases["conformance/bad"].find("failure").text)
        # A run that took under a millisecond is a time; an entry that ran nothing has none.
        self.assertEqual(cases["ledger/quick"].get("time"), "0.000")
        self.assertEqual(cases["ledger/gap"].get("time"), "0.120")
        self.assertIsNone(cases["ledger/gone"].get("time"))
        self.assertIn("no target", cases["ledger/gone"].find("system-out").text)
        # A refused name did no work, and the corpus test's own seconds are no case's.
        self.assertIsNone(cases["m::walk"].get("time"))
        self.assertNotIn("conformance::adapter::the_corpus", cases)

    def test_a_log_whose_cases_have_no_seconds_still_reads_with_no_time(self):
        cases_log = self.log("     Running tests/corpus.rs (target/gate/deps/corpus-4e5f)\n"
                             "case conformance/old started\ntest conformance/old ... ok\n"
                             "case ledger/old started\ntest ledger/old ... FAILED\n"
                             "test result: FAILED. 0 passed; 1 failed\n")
        result = job_results("tests", [], False, [("failure", "Run the named tests")], "Run the named tests",
                             ["conformance/old", "ledger/old"], {}, cases_log, None)
        cases = self.cases(result)
        self.assertEqual(set(cases), {"conformance/old", "ledger/old"})
        self.assertIsNone(cases["conformance/old"].get("time"))
        self.assertIsNone(cases["ledger/old"].get("time"))
        self.assertIsNotNone(cases["ledger/old"].find("failure"))

    def test_a_refused_name_is_a_failed_test_that_says_what_to_name(self):
        why = "m::walk walks every case; name conformance/<id> for the part you changed"
        refused = self.log("m::walk\t" + why + "\nnot-a-line\n")
        written = os.path.join(tempfile.mkdtemp(), "tests.xml")
        main(["job", "--job", "tests", "--out", written, "--refused", refused])
        root = ET.parse(written).getroot()
        cases = {case.get("name"): case for case in root.iter("testcase")}
        self.assertEqual(set(cases), {"m::walk"})
        self.assertEqual(cases["m::walk"].find("failure").text, why)
        # Beside tests that ran, the refusal is one more failed test of the job.
        log = self.log("     Running unittests src/lib.rs (target/gate/deps/whitefoot-0a1b)\n"
                       "test a::b ... ok <0.1s>\ntest result: ok. 1 passed\n")
        result = job_results("tests", [log], False, [("success", "Run the named tests")],
                             "Run the named tests", [], {}, None, None, [("m::walk", why)])
        cases = self.cases(result)
        self.assertEqual(set(cases), {"a::b", "m::walk"})
        self.assertIsNone(cases["a::b"].find("failure"))
        self.assertIn("conformance/<id>", cases["m::walk"].find("failure").text)

    def test_a_skipped_name_is_a_skipped_test_that_says_why_and_a_refused_name_still_fails(self):
        why = "m::walk walks every case; name conformance/<id> for the part you changed"
        skipped = self.log("m::walk\t" + why + "\n")
        written = os.path.join(tempfile.mkdtemp(), "tests.xml")
        main(["job", "--job", "tests", "--out", written, "--skipped", skipped])
        root = ET.parse(written).getroot()
        cases = {case.get("name"): case for case in root.iter("testcase")}
        self.assertEqual(set(cases), {"m::walk"})
        self.assertEqual(self.skipped_message(cases["m::walk"]), why)
        self.assertIsNone(cases["m::walk"].find("failure"))
        # Beside a test that passed and a refused name, the skipped name is one more skipped test of the job.
        log = self.log("     Running unittests src/lib.rs (target/gate/deps/whitefoot-0a1b)\n"
                       "test a::b ... ok <0.1s>\ntest result: ok. 1 passed\n")
        result = job_results("tests", [log], False, [("success", "Run the named tests")],
                             "Run the named tests", [], {}, None, None, [("m::bad", why)],
                             skipped=[("m::walk", why)])
        cases = self.cases(result)
        self.assertEqual(set(cases), {"a::b", "m::walk", "m::bad"})
        self.assertIsNone(cases["a::b"].find("failure"))
        self.assertIsNotNone(cases["m::walk"].find("skipped"))
        self.assertIsNone(cases["m::walk"].find("failure"))
        self.assertIsNotNone(cases["m::bad"].find("failure"))

    def test_a_binary_under_the_build_directory_layout_is_read(self):
        # Cargo's build-directory layout puts each test binary under
        # `build/<package>/<hash>/out/` rather than `deps/`.
        log = ("  Executable unittests src/lib.rs (target/gate/build/whitefoot/4d53a794b74de38a/out/whitefoot-4d53a794b74de38a)\n"
               "     Running unittests src/lib.rs (target/gate/build/whitefoot/4d53a794b74de38a/out/whitefoot-4d53a794b74de38a)\n"
               "\nrunning 1 test\ntest driver::tests::reads_a_receipt ... ok\n\n"
               "test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 3176 filtered out\n")
        built, ran, _ = parse(lines_of([self.log(log)], False))
        self.assertEqual([name for name, _ in built], ["unittests src/lib.rs"])
        self.assertEqual([binary.cases for binary in ran], [{"driver::tests::reads_a_receipt": "passed"}])


if __name__ == "__main__":
    if sys.argv[1:] == ["--self-test"]:
        unittest.main(argv=[sys.argv[0]])
    else:
        sys.exit(main(sys.argv[1:]))
