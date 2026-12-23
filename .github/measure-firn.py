#!/usr/bin/env python3
"""What the measurements `firn-build` and `firn-bytes` run (`wf-agents.toml`, `[ci.measure.firn-build]` and
`[ci.measure.firn-bytes]`): the compiler's build seconds and its build bytes on a Whitefoot program.

    measure-firn.py --self-test
    measure-firn.py pieces MEASURE         the pieces the request names, one a line (the pieces phase)
    measure-firn.py prepare MEASURE        the untimed step in one side's checkout (the prepare phase)
    measure-firn.py time MEASURE           one run of one piece in one side's checkout (the time phase)
    measure-firn.py source PROGRAM         the directory of the pinned source of a downstream program, one line

`measure/firn-build` and `measure/firn-bytes` call it, as the measure workflow runs them in the three checkouts
(`.github/workflows/measure.yml`, `ci/measure.py`); the environment is what that harness gives a measurement. What a
script gives it besides is the compiler of the side: `$MEASURE_SCRATCH/compiler-tree` names the tree
`.github/measure-build-cache.sh` built for the side's commit.

The programs are a table below: Firn's `firn-test`, Halo's end-to-end program and Snowghost's layout oracle, which live in
their own repositories and are fetched at the commits `.github/measure-programs.pin` names. Snowghost's has no edits: a
request for it names only scenarios that edit nothing (`cold-build`, `cold-check`, `none`). Every side builds the same source, read at one path, with
the compiler of its own commit. The `source` command gives that path to the scripts that are not of this file's two
measurements and build or check `firn-test` all the same: `measure/compare-firn`, `measure/firn-check-time`,
`measure/handoff-latency` and the manual workflow `.github/workflows/io-bench.yml`; it reads the pin file of the checkout `$MEASURE_CANDIDATE` names and
keeps the fetched copy where `firn-build` keeps it.

`firn-build` times the compiler. A piece is a scenario: a build from nothing (`cold-build`), a check from nothing
(`cold-check`), a rebuild with no edit (`none`) and a rebuild after one edit of a constant (`edit-line`), of the `doc`
string of an interface record (`edit-doc-interface`), of the `doc` string of a function (`edit-doc-body`) and of the body
of a function called from many places (`edit-function-body`). A rebuild starts from a copy of the cache a build from
nothing left; the build from nothing is made once for the compiler, the program and the commit it reads, and kept on the
machine, so that the slices of one request share it. Its metrics are the seconds of the compiler's process (`wall`) and,
for a build, those `--report` gives for its front end, split, clang compile and link (`front_end`, `split`, `clang`,
`link`); a check has no parts, and writes 0 for them.

`firn-bytes` counts bytes and times nothing. A piece is a scenario and a quantity, `SCENARIO:QUANTITY`; a quantity that a
scenario has no comparison for has no piece. Its one metric is `bytes`. The sides are built in a process space of their
own where the compiler's process id is the same every time, which the compiler writes into the program. A side's
quantities are worked out in the prepare phase and the time phase gives them back, so that every round holds the same
numbers. The differences are those of the side's build from the base's, by places: the base's own are 0, the twin's are
the compiler's own uncertainty, the candidate's are what its change did.

Every step a phase takes is timed (`Account`): each line it prints on standard error says what the step was, and its
seconds by the clock and, for a run of the compiler, the processor seconds of the compiler's process tree; the same rows
are added to `details/steps.tsv` in the directory the sides of a slice share. After timing succeeds, a request with
`publish_details` set to `yes` can publish the file in the slice's separate details artifact if time remains. A staging
or upload failure produces a warning and leaves a valid timing CSV usable by the engine. The rows of a prepare call
also go to the run's step summary (`$GITHUB_STEP_SUMMARY`) where the harness gives one.

An argument the request gives and this file does not know is refused with the words it knows.
"""

import argparse
import contextlib
import functools
import io
import json
import os
import re
import resource
import shutil
import subprocess
import sys
import tempfile
import time
import unittest
from unittest import mock
from pathlib import Path
from typing import NamedTuple

BUILD_SCENARIOS = (
    "cold-build",
    "cold-check",
    "none",
    "edit-line",
    "edit-doc-interface",
    "edit-doc-body",
    "edit-function-body",
)
# What a request that names no scenario of `firn-build` gets: the check from a fresh cache, on the CPUs 0 to 3. The first
# slice of a request is six rounds of every scenario on three sides, and on the NUC the job of the first slice of
# `cold-check` took 15 minutes with the compilers kept and 18 with both built, that of `edit-function-body` 34 with both
# compilers and the kept builds built; a default is held to a first slice of at most 40 minutes, so a default that held
# both would pass it. Every other scenario is asked for by name, one to a request
# (`research/experiments/measure-firn-first-run/`).
DEFAULT_BUILD_SCENARIOS = ("cold-check",)
DEFAULT_BUILD_CPUS = 4
BYTES_SCENARIOS = (
    "cold-build",
    "none",
    "edit-line",
    "edit-doc-interface",
    "edit-doc-body",
    "edit-function-body",
    "ten-builds",
)
# What a request that names no scenario of `firn-bytes` gets: every scenario but `ten-builds`, which ten more builds of
# each side make; it is asked for by name. On the NUC the job of a request of this set, whose time is its preparation,
# took 20 minutes with the candidate's compiler built, and one of `ten-builds` 46
# (`research/experiments/measure-firn-first-run/`).
DEFAULT_BYTES_SCENARIOS = tuple(scenario for scenario in BYTES_SCENARIOS if scenario != "ten-builds")
# The quantities of a scenario of `firn-bytes`, which are its pieces.
COLD_QUANTITIES = ("llvm_bytes", "program_bytes", "fragment_text", "cache_written", "llvm_differs", "program_differs")
REBUILD_QUANTITIES = ("fragment_text", "cache_written", "program_bytes")
GROWTH_QUANTITIES = ("cache_bytes", "thinlto_bytes")
# The metrics of `firn-build`, in the order it writes them.
BUILD_METRICS = ("wall", "front_end", "split", "clang", "link")
# What `--report` calls the seconds of a build's parts.
REPORT_PARTS = (
    ("front_end", "front_end_ms"),
    ("split", "split_ms"),
    ("clang", "compile_ms"),
    ("link", "link_ms"),
)
# The edit each scenario that edits makes.
EDIT_OF = {
    "edit-line": "line",
    "edit-doc-interface": "doc-interface",
    "edit-doc-body": "doc-body",
    "edit-function-body": "function-body",
}
# How many builds in a row make the cache grow, which `ten-builds` counts.
GROWTH_BUILDS = 10
# How many kept results of a kind stay on the machine.
KEEP = 6
TAIL = 50
CHUNK = 1 << 20
HEX40 = re.compile(r"[0-9a-f]{40}")
DEFAULT_CORE = "2"
FOUR_CPUS = "0-3"


class Failure(Exception):
    """The measurement is refused or a command failed: the message says why."""


class Edit(NamedTuple):
    """`old` occurs once in `file` (a path in the program's source) and becomes `new`."""

    file: str
    old: str
    new: str


class Program(NamedTuple):
    graph: str
    entry: str
    # The flags of a build of the program; a check takes none of them.
    flags: tuple
    # The edit of each kind (`EDIT_OF`'s values) the program has; a scenario whose kind it lacks is refused.
    edits: dict
    # The file, text and the values (as the text's `{value}`) of the edit that makes the cache grow, one a build; None
    # for a program without one, for which `ten-builds` is refused.
    growth: object
    submodules: tuple


def firn_edits(prefix: str) -> tuple:
    doc = "Reads one byte, or zero at a position the range does not hold."
    reworded = "Reads one byte, or else zero at a position the range does not hold."
    # The loop of `bytes_new`, which most of Firn calls: `start +wrap offset` occurs ten times in Firn, so the lines
    # before it name this one.
    loop = (
        "    let short = slots_new::<u8, 24>();\n"
        "    for @copy (offset in 0_u64..length) {\n"
        "      let position = start +wrap offset;\n"
    )
    bytes_wf = prefix + "bytes/bytes.wf"
    edits = {
        "line": Edit(bytes_wf, "if length <= 24_u64 {", "if length <= 23_u64 {"),
        "doc-interface": Edit(prefix + "bytes/module.wfm", doc, reworded),
        "doc-body": Edit(bytes_wf, doc, reworded),
        "function-body": Edit(bytes_wf, loop, loop.replace("start +wrap offset", "offset +wrap start")),
    }
    growth = (bytes_wf, "if length <= 24_u64 {", "if length <= {value}_u64 {", [24 - k for k in range(1, GROWTH_BUILDS + 1)])
    return edits, growth


def halo_edits() -> tuple:
    truthy = (
        '  doc "Nil and False are false; every other value is true.";\n'
        "  match v {\n"
        "    Nil() => {\n      return False();\n    }\n"
        "    False() => {\n      return False();\n    }\n"
        "    True() => {\n      return True();\n    }\n"
        "    Num(n: x) => {\n      return True();\n"
    )
    edits = {
        "line": Edit("lib/halo/heap/gc.wf", "let amount = 32_u64;", "let amount = 33_u64;"),
        "doc-interface": Edit(
            "lib/halo/value/module.wfm",
            "Lua truth: every value except nil and false is true.",
            "Lua truth: every value except nil and false counts as true.",
        ),
        "doc-body": Edit(
            "lib/halo/value/value.wf",
            "Nil and False are false; every other value is true.",
            "Nil and False are false; every other kind of value is true.",
        ),
        "function-body": Edit("lib/halo/value/value.wf", truthy, truthy[: truthy.rindex("True()")] + "False();\n"),
    }
    growth = ("lib/halo/heap/gc.wf", "let amount = 32_u64;", "let amount = {value}_u64;", [32 + k for k in range(1, GROWTH_BUILDS + 1)])
    return edits, growth


_FIRN_TEST = firn_edits("firn/")
_HALO = halo_edits()
PROGRAMS = {
    "firn-test": Program(
        "firn/modules.wfg", "firn", ("--par", "--par-call-grain", "off"), _FIRN_TEST[0], _FIRN_TEST[1], ("deps/halo-wf",)
    ),
    "halo-e2e": Program("tests/halo-e2e/modules.wfg", "test", (), _HALO[0], _HALO[1], ()),
    # The entry of Snowghost's renderer that reaches the most of it: layout, style, fonts, the HTML tree and the page.
    "snowghost": Program("renderer/modules.wfg", "layout_oracle", (), {}, None, ()),
}
DEFAULT_PROGRAM = "firn-test"
MEASURES = ("firn-build", "firn-bytes")


class Arguments(NamedTuple):
    program: str
    fragments: object
    scenarios: tuple
    cpus: int


def parse_arguments(text: str, measure: str) -> Arguments:
    """The words of a request to `firn-build` or `firn-bytes`, or the refusal that names the words each takes."""
    if measure not in MEASURES:
        raise Failure(f"{measure} is no measurement of this file: it holds {' and '.join(MEASURES)}")
    scenarios_of = BUILD_SCENARIOS if measure == "firn-build" else BYTES_SCENARIOS
    allowed = ("program=", "fragments=", "scenarios=") + (("cpus=",) if measure == "firn-build" else ())
    known = "; ".join(f"{word}..." for word in allowed)
    program, fragments, cpus = DEFAULT_PROGRAM, None, DEFAULT_BUILD_CPUS
    scenarios = DEFAULT_BUILD_SCENARIOS if measure == "firn-build" else DEFAULT_BYTES_SCENARIOS
    seen = set()
    for word in text.split():
        key, equals, value = word.partition("=")
        if not equals or key + "=" not in allowed:
            raise Failure(f"{measure} takes no argument {word!r}: it takes {known}")
        if key in seen:
            raise Failure(f"{measure}: the argument {key}= is given twice")
        seen.add(key)
        if key == "program":
            if value not in PROGRAMS:
                raise Failure(f"{measure}: program={value} is no program: it takes {', '.join(PROGRAMS)}")
            program = value
        elif key == "fragments":
            if value not in ("module", "function"):
                raise Failure(f"{measure}: fragments={value} is neither module nor function")
            fragments = value
        elif key == "scenarios":
            names = value.split(",")
            for name in names:
                if name not in scenarios_of:
                    raise Failure(f"{measure}: scenarios={name} is no scenario: it takes {', '.join(scenarios_of)}")
            if len(set(names)) != len(names):
                raise Failure(f"{measure}: scenarios= names a scenario twice")
            scenarios = tuple(name for name in scenarios_of if name in names)
        else:
            if value not in ("1", "4"):
                raise Failure(f"{measure}: cpus={value} is neither 1 nor 4: the compiler is held to one CPU or to the CPUs 0 to 3")
            cpus = int(value)
    chosen = PROGRAMS[program]
    for name in scenarios:
        if (name in EDIT_OF and EDIT_OF[name] not in chosen.edits) or (name == "ten-builds" and chosen.growth is None):
            takes = [name for name in scenarios_of if not (name in EDIT_OF and EDIT_OF[name] not in chosen.edits)
                     and not (name == "ten-builds" and chosen.growth is None)]
            raise Failure(f"{measure}: program={program} has no edit for the scenario {name}; name scenarios= among {', '.join(takes)}")
    return Arguments(program, fragments, scenarios, cpus)


def pieces_of(measure: str, arguments: Arguments) -> list:
    """The pieces a request measures, in the order written. A scenario of `firn-bytes` has the quantities it has a
    comparison or a count for, and no piece for one it has none for."""
    if measure == "firn-build":
        return list(arguments.scenarios)
    pieces = []
    for scenario in arguments.scenarios:
        quantities = COLD_QUANTITIES if scenario == "cold-build" else GROWTH_QUANTITIES if scenario == "ten-builds" else REBUILD_QUANTITIES
        pieces += [f"{scenario}:{quantity}" for quantity in quantities]
    return pieces


def parse_pins(text: str) -> dict:
    """`name url commit` lines of `measure-programs.pin`: the repository and the 40 hex digits of the commit of each
    program."""
    pins = {}
    for number, line in enumerate(text.splitlines(), 1):
        line = line.split("#", 1)[0].strip()
        if not line:
            continue
        parts = line.split()
        if len(parts) != 3:
            raise Failure(f"measure-programs.pin, line {number}: {line!r} is not `name url commit`")
        name, url, commit = parts
        if name not in PROGRAMS:
            raise Failure(f"measure-programs.pin, line {number}: {name} is no downstream program")
        if not url.startswith("https://"):
            raise Failure(f"measure-programs.pin, line {number}: {url} is not an https address")
        if not HEX40.fullmatch(commit):
            raise Failure(f"measure-programs.pin, line {number}: {commit} is not 40 hex digits")
        if name in pins:
            raise Failure(f"measure-programs.pin, line {number}: {name} is pinned twice")
        pins[name] = (url, commit)
    for name in PROGRAMS:
        if name not in pins:
            raise Failure(f"measure-programs.pin pins no commit for {name}")
    return pins


def read_pins(candidate: Path) -> dict:
    return parse_pins((candidate / ".github" / "measure-programs.pin").read_text(encoding="utf-8"))


def edit_text(text: str, edit: Edit, program: str) -> str:
    """The text with the edit made. `edit.old` must occur once."""
    found = text.count(edit.old)
    if found != 1:
        raise Failure(
            f"{program}: the text an edit of the measurement changes occurs {found} times in {edit.file}, not once: "
            f"{edit.old[:60]!r}; the measurement's edits must follow the source (`.github/measure-firn.py`)"
        )
    return text.replace(edit.old, edit.new)


def edit_file(root: Path, edit: Edit, program: str) -> Path:
    path = root / edit.file
    if not path.is_file():
        raise Failure(f"{program}: the source has no file {edit.file}, which an edit of the measurement changes")
    return path


def apply_edit(root: Path, edit: Edit, program: str) -> str:
    """Makes the edit in the source under `root` and returns the text of the file before it."""
    path = edit_file(root, edit, program)
    before = path.read_text(encoding="utf-8")
    path.write_text(edit_text(before, edit, program), encoding="utf-8")
    return before


class Edited:
    """With the edit made in the source under `root`, and the file as it was after."""

    def __init__(self, root: Path, edit: Edit, program: str):
        self.root, self.edit, self.program = root, edit, program

    def __enter__(self):
        self.before = apply_edit(self.root, self.edit, self.program)

    def __exit__(self, *_):
        (self.root / self.edit.file).write_text(self.before, encoding="utf-8")


def growth_edit(program: Program, number: int) -> Edit:
    """The edit of the number-th build (from 1) of the series that makes the cache grow."""
    file, old, template, values = program.growth
    return Edit(file, old, template.replace("{value}", str(values[number - 1])))


def edits_of(program: Program, scenarios) -> list:
    """The edits the scenarios make, those that edit."""
    return [program.edits[EDIT_OF[scenario]] for scenario in scenarios if scenario in EDIT_OF]


def check_edits(source: Path, program_name: str, scenarios) -> None:
    """Refuses a source the edits of the scenarios do not fit, before anything is built."""
    program = PROGRAMS[program_name]
    for edit in edits_of(program, scenarios):
        edit_text(edit_file(source, edit, program_name).read_text(encoding="utf-8"), edit, program_name)
    if "ten-builds" in scenarios:
        edit = growth_edit(program, 1)
        edit_text(edit_file(source, edit, program_name).read_text(encoding="utf-8"), edit, program_name)


def differing_bytes(a: Path, b: Path) -> int:
    """How many places the two files differ in: a place one file lacks counts."""
    differing = 0
    with open(a, "rb") as first, open(b, "rb") as second:
        while True:
            x, y = first.read(CHUNK), second.read(CHUNK)
            if not x and not y:
                return differing
            if x != y:
                differing += abs(len(x) - len(y)) + sum(1 for p, q in zip(x, y) if p != q)


def tree_files(root: Path) -> dict:
    """Each regular file under `root`: its path from `root`, size and modification time."""
    files = {}
    for here, _, names in os.walk(root):
        for name in names:
            path = Path(here) / name
            info = path.lstat()
            if path.is_file() and not path.is_symlink():
                files[str(path.relative_to(root))] = (info.st_size, info.st_mtime_ns)
    return files


def written_bytes(before: dict, after: dict) -> int:
    """The size of the files `after` holds that `before` lacks or holds as another size or time."""
    return sum(size for path, (size, mtime) in after.items() if before.get(path) != (size, mtime))


def tree_bytes(root: Path) -> int:
    return sum(size for size, _ in tree_files(root).values())


def thinlto_bytes(root: Path) -> int:
    """The size of the files under `root` that lie in a directory named `thinlto`, however deep."""
    return sum(size for path, (size, _) in tree_files(root).items() if "thinlto" in Path(path).parts[:-1])


def parse_report(stdout: str) -> dict:
    """The `build` object of the `--report` line of a build."""
    for line in stdout.splitlines():
        if line.startswith('{"build"'):
            return json.loads(line)["build"]
    raise Failure("the compiler printed no build report: " + "\n".join(stdout.splitlines()[-5:]))


def clean_environment() -> dict:
    """The environment the compiler runs in: no instrumentation of the gate's own and no wrapper reaches it."""
    env = {
        key: value
        for key, value in os.environ.items()
        if not key.startswith(("WHITEFOOT_", "CARGO_PROFILE_", "MEASURE_"))
        and key not in {"RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS", "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER", "CARGO_TARGET_DIR", "CCC_OVERRIDE_OPTIONS"}
    }
    env["LC_ALL"] = "C"
    return env


class Step(NamedTuple):
    """One thing a call of a phase did: what it was, its seconds by the clock, the processor seconds of the compiler's
    process tree where it ran the compiler (else None), and the seconds the compiler's report gives for the parts of a
    build (else empty)."""

    what: str
    wall: float
    cpu: object
    parts: dict


class Account:
    """The seconds of the steps of one call of a phase, in the order they ended. Each step is printed on standard error
    and added to `steps.tsv` in the slice's details directory as a row of tab-separated side,
    phase, call (the round and piece of a time call, else empty), step, wall seconds, processor seconds (empty for none)
    and the parts as `name=seconds` words."""

    def __init__(self, measure: str, side: str, phase: str, call: str, details: Path):
        self.measure, self.side, self.phase, self.call, self.details = measure, side, phase, call, details
        self.steps = []

    def record(self, what: str, wall: float, cpu=None, parts=None) -> None:
        step = Step(what, wall, cpu, dict(parts or {}))
        self.steps.append(step)
        shown = what[len(self.side) + 2 :] if what.startswith(self.side + ", ") else what
        words = f"{wall:.2f} s wall" + ("" if cpu is None else f", {cpu:.2f} s cpu")
        print(f"measure-firn: {self.side}, {self.phase}{self.named()}: {shown}: {words}", file=sys.stderr, flush=True)
        cells = [self.side, self.phase, self.call, what, f"{wall:.3f}", "" if cpu is None else f"{cpu:.3f}",
                 " ".join(f"{name}={seconds:.3f}" for name, seconds in step.parts.items())]
        with open(self.details / "steps.tsv", "a", encoding="utf-8") as handle:
            handle.write("\t".join(cell.replace("\t", " ").replace("\n", " ") for cell in cells) + "\n")

    def named(self) -> str:
        return f", {self.call}" if self.call else ""

    def summary(self) -> str:
        """The steps as a markdown table under a heading naming the measurement, side and phase."""
        lines = [f"### {self.measure}, {self.side}, {self.phase}{self.named()}", "", "| step | wall s | cpu s | parts s |", "| --- | ---: | ---: | --- |"]
        for step in self.steps:
            cpu = "" if step.cpu is None else f"{step.cpu:.2f}"
            parts = " ".join(f"{name} {seconds:.2f}" for name, seconds in step.parts.items())
            lines.append(f"| {step.what.replace('|', '/')} | {step.wall:.2f} | {cpu} | {parts} |")
        return "\n".join(lines) + "\n\n"


# The account of the call of a phase that is running, if any: the helpers below that no call owns (the fetch of a source,
# a run of the compiler) record into it.
ACCOUNT = None


def note_step(what: str, wall: float, cpu=None, parts=None) -> None:
    if ACCOUNT is not None:
        ACCOUNT.record(what, wall, cpu, parts)


@contextlib.contextmanager
def step(what: str):
    """The seconds of the block, noted on the account, a block that raised included."""
    started = time.monotonic()
    try:
        yield
    finally:
        note_step(what, time.monotonic() - started)


def write_summary(env: dict, account: Account) -> None:
    """Appends the account to the run's step summary where the harness gives one."""
    target = env.get("GITHUB_STEP_SUMMARY")
    if not target:
        return
    try:
        with open(target, "a", encoding="utf-8") as handle:
            handle.write(account.summary())
    except OSError as why:
        print(f"measure-firn: the step summary could not be written: {why}", file=sys.stderr)


def accounted(measure: str, phase: str):
    """Runs a phase function, `function(env, ...)`, under an account: the call's own seconds from entry to return are its
    last step, and a prepare call's steps go to the step summary, a call that raised included."""

    def decorate(function):
        @functools.wraps(function)
        def call(env, *rest, **named):
            global ACCOUNT
            call_of = f"round {env['MEASURE_ROUND']}, {env['MEASURE_PIECE']}" if phase == "time" and "MEASURE_PIECE" in env and "MEASURE_ROUND" in env else ""
            details = Path(env["MEASURE_SCRATCH"]).parent / "details"
            if phase == "prepare":
                details.mkdir(exist_ok=True)
            account = Account(measure, env["MEASURE_SIDE"], phase, call_of, details)
            earlier, ACCOUNT = ACCOUNT, account
            started = time.monotonic()
            try:
                return function(env, *rest, **named)
            finally:
                account.record("the whole call", time.monotonic() - started)
                ACCOUNT = earlier
                if phase == "prepare":
                    write_summary(env, account)

        return call

    return decorate


def children_cpu() -> float:
    """The user and system seconds of the children this process has waited for."""
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return usage.ru_utime + usage.ru_stime


def note_compiler_build(env: dict) -> None:
    """The seconds the wrapper took to find or build the side's compiler (`MEASURE_FIRN_COMPILER_SECONDS`), as a step."""
    text = env.get("MEASURE_FIRN_COMPILER_SECONDS")
    if text is None:
        return
    try:
        seconds = float(text)
    except ValueError:
        seconds = -1.0
    if not 0 <= seconds < 1e6:
        raise Failure(f"MEASURE_FIRN_COMPILER_SECONDS is {text!r}, not a number of seconds")
    note_step(f"{env['MEASURE_SIDE']}, the compiler of the side: build, or the finding of the kept one", seconds)


def run(argv: list, where: str, cwd=None) -> tuple:
    """Runs the compiler and returns its seconds and standard output; fails, with the end of its output, when it does
    not exit with 0. `where` says which side, program and scenario it was. The run is a step of the account, with the
    processor seconds of the compiler's process tree (the children's total before and after, exact because one child runs
    at a time) and, for a build, the seconds its report gives for its parts."""
    cpu_before = children_cpu()
    started = time.monotonic()
    done = subprocess.run(argv, cwd=cwd, env=clean_environment(), stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    seconds = time.monotonic() - started
    out = done.stdout.decode("utf-8", "replace")
    parts = {}
    with contextlib.suppress(Failure, ValueError, KeyError, TypeError):
        report = parse_report(out)
        parts = {part: report[key] / 1000.0 for part, key in REPORT_PARTS}
    note_step(where, seconds, children_cpu() - cpu_before, parts)
    if done.returncode != 0:
        tail = "\n".join((out + done.stderr.decode("utf-8", "replace")).splitlines()[-TAIL:])
        raise Failure(f"{where}: the compiler exited with {done.returncode}; the end of its output:\n{tail}")
    return seconds, out


def in_own_pid_space(argv: list) -> list:
    """The command, run where its process id is the same every time: the compiler writes it into the program."""
    if shutil.which("bwrap") is None:
        raise Failure(
            "the machine has no bwrap, which firn-bytes runs the compiler under, so that its process id, which it writes "
            "into the program, is the same in every build; install bubblewrap on the machine"
        )
    return ["bwrap", "--dev-bind", "/", "/", "--unshare-pid", "--"] + argv


def pinned(cpus: int) -> list:
    """What starts a command held to the CPUs a request asks for: one, the harness's `MEASURE_CORE`, or 0 to 3."""
    return ["taskset", "-c", os.environ.get("MEASURE_CORE", DEFAULT_CORE) if cpus == 1 else FOUR_CPUS]


def copy_tree(source: Path, dest: Path) -> None:
    if dest.exists():
        shutil.rmtree(dest)
    shutil.copytree(source, dest, symlinks=True, ignore=shutil.ignore_patterns(".git"))


def cache_root() -> Path:
    """Where the machine keeps what a measurement keeps from one slice to the next (`.github/measure-build-cache.sh`)."""
    return Path(os.environ.get("MEASURE_CACHE_ROOT") or Path.home() / ".cache" / "whitefoot-measure")


def trim(directory: Path, keep: int) -> None:
    """Removes the entries of `directory` beyond the `keep` newest by their `done` file; an entry without one is gone."""
    entries = sorted(
        (entry for entry in directory.iterdir() if entry.is_dir()),
        key=lambda entry: (entry / "done").stat().st_mtime_ns if (entry / "done").exists() else -1,
        reverse=True,
    )
    for entry in entries[keep:]:
        shutil.rmtree(entry, ignore_errors=True)


def fetch_program(name: str, dest: Path, pins: dict) -> None:
    """The source of a downstream program at `dest`: the pinned commit, as files."""
    program = PROGRAMS[name]
    url, commit = pins[name]
    if dest.exists():
        shutil.rmtree(dest)
    dest.mkdir(parents=True)
    env = dict(os.environ, GIT_TERMINAL_PROMPT="0")

    def git(*args):
        with step(f"{name}: git {' '.join(args[:2])}"):
            done = subprocess.run(["git", *args], cwd=dest, env=env, stdin=subprocess.DEVNULL, capture_output=True)
        if done.returncode != 0:
            tail = "\n".join(done.stderr.decode("utf-8", "replace").splitlines()[-TAIL:])
            raise Failure(f"{name}: git {' '.join(args[:2])} failed with {done.returncode}:\n{tail}")

    git("init", "-q")
    git("fetch", "-q", "--depth", "1", url, commit)
    git("checkout", "-q", "--detach", "FETCH_HEAD")
    for module in program.submodules:
        git("submodule", "update", "-q", "--init", "--depth", "1", module)
    # What is built is the files: a submodule's `.git` is a file, the repository's a directory.
    for here, dirs, files in os.walk(dest):
        if ".git" in dirs:
            shutil.rmtree(Path(here) / ".git")
            dirs.remove(".git")
        if ".git" in files:
            (Path(here) / ".git").unlink()


class Source(NamedTuple):
    """The source of the program a request builds, and what names it: the commit of the downstream's pin."""

    root: Path
    ident: str


def program_source(name: str, pins: dict, root: Path) -> Source:
    """Where the program's source is: a kept copy of the pinned commit, fetched once for the machine."""
    commit = pins[name][1]
    kept = root / "downstream"
    kept.mkdir(parents=True, exist_ok=True)
    entry = kept / f"{name}-{commit[:12]}"
    if not (entry / "done").exists():
        shutil.rmtree(entry, ignore_errors=True)
        building = kept / f".{name}-{commit[:12]}-{os.getpid()}"
        fetch_program(name, building / "source", pins)
        (building / "done").touch()
        os.rename(building, entry)
    (entry / "done").touch()
    trim(kept, KEEP)
    return Source(entry / "source", commit)


def source_of(name: str, candidate: str) -> Source:
    """The pinned source of the program `name`, fetched into the machine's kept copies if it is not there: the pin file
    is the one of the checkout `candidate` names."""
    if name not in PROGRAMS:
        raise Failure(f"source: {name} is no program: it takes {', '.join(PROGRAMS)}")
    if not candidate:
        raise Failure("source: MEASURE_CANDIDATE names no checkout, so there is no pin file to read")
    return program_source(name, read_pins(Path(candidate)), cache_root())


def compile_argv(compiler: Path, program: Program, src: Path, fragments, *, cache=None, check=False, llvm=None, out=None, report=True) -> list:
    """The compiler's command line: a build of the program into `out` with a cache, a check, or its LLVM text in `llvm`."""
    argv = [str(compiler)]
    if check:
        argv += ["--check"]
    else:
        argv += list(program.flags)
        if fragments and cache is not None and llvm is None:
            argv += ["--fragments", fragments]
    argv += ["--graph", str(src / program.graph), "--entry", program.entry]
    if cache is not None:
        argv += ["--cache", str(cache)]
    if llvm is not None:
        argv += ["--emit-llvm", "-o", str(llvm)]
    elif not check:
        argv += ["-o", str(out)]
    if report and not check and llvm is None:
        argv += ["--report"]
    return argv


class Place(NamedTuple):
    """Where one side of a request works: the paths the harness gives it and the compiler of its commit."""

    side: str
    scratch: Path
    shared: Path
    compiler: Path
    tree: Path
    candidate: Path


def place_of(env: dict) -> Place:
    scratch = Path(env["MEASURE_SCRATCH"])
    tree = Path((scratch / "compiler-tree").read_text(encoding="utf-8").strip()) if (scratch / "compiler-tree").exists() else None
    if tree is None or not (tree / "compiler" / "target" / "gate" / "whitefootc").exists():
        raise Failure(
            f"the compiler the prepare phase used is gone ({tree or 'no record of it'}); the side must be prepared again"
        )
    return Place(env["MEASURE_SIDE"], scratch, scratch.parent, tree / "compiler" / "target" / "gate" / "whitefootc", tree, Path(env["MEASURE_CANDIDATE"]))


def side_source(place: Place, args: Arguments) -> Source:
    return program_source(args.program, read_pins(place.candidate), cache_root())


def warm_key(place: Place, args: Arguments, source: Source) -> str:
    """What names the kept result of a build from nothing: the compiler's tree (which holds its commit and what it was
    built with), the program, the commit its source is, and how the cache is split."""
    return f"{place.tree.parent.name}-{args.program}-{source.ident[:12]}-{args.fragments or 'default'}"


def warm_cache(place: Place, args: Arguments, source: Source, work_src: Path) -> Path:
    """The cache a build from nothing left, built once for the compiler, program and commit and kept on the machine."""
    kept = cache_root() / "warm"
    kept.mkdir(parents=True, exist_ok=True)
    entry = kept / warm_key(place, args, source)
    if (entry / "done").exists():
        (entry / "done").touch()
        note_step(f"{place.side}, {args.program}, the build from nothing that the rebuilds start from: kept, not built", 0.0)
        return entry / "cache"
    shutil.rmtree(entry, ignore_errors=True)
    entry.mkdir(parents=True)
    program = PROGRAMS[args.program]
    out = entry / "program"
    run(
        compile_argv(place.compiler, program, work_src, args.fragments, cache=entry / "cache", out=out),
        f"{place.side}, {args.program}, the build from nothing that the rebuilds start from",
    )
    out.unlink()
    (entry / "done").touch()
    trim(kept, KEEP)
    return entry / "cache"


# ----------------------------------------------------------------------------------------------------------------
# the phases of firn-build


def stage_source(place: Place, source: Source) -> Path:
    """A copy of the program's source at the one path every side and every build reads it at."""
    src = place.shared / "src"
    with step(f"{place.side}, the copy of the source"):
        copy_tree(source.root, src)
    return src


@accounted("firn-build", "prepare")
def prepare_build(env: dict) -> None:
    args = parse_arguments(env.get("MEASURE_ARGUMENTS", ""), "firn-build")
    place = place_of(env)
    note_compiler_build(env)
    pieces = (env.get("MEASURE_PIECES") or "").split() or pieces_of("firn-build", args)
    source = side_source(place, args)
    check_edits(source.root, args.program, pieces)
    src = stage_source(place, source)
    program = PROGRAMS[args.program]
    # The side's compiler is its own: one trial check shows at once that it accepts the source.
    run(compile_argv(place.compiler, program, src, None, check=True), f"{place.side}, {args.program}, a trial check")
    if any(piece == "none" or piece in EDIT_OF for piece in pieces):
        warm_cache(place, args, source, src)
    base_tree = place.shared / "base" / "compiler-tree"
    if place.side == "twin" and base_tree.exists():
        same = base_tree.read_text() == (place.scratch / "compiler-tree").read_text()
        print(f"the compiler of the twin is {'the same tree as' if same else 'another tree than'} the base's", flush=True)


@accounted("firn-build", "time")
def time_build(env: dict) -> dict:
    """The metrics of one run of one scenario in one side."""
    args = parse_arguments(env.get("MEASURE_ARGUMENTS", ""), "firn-build")
    place = place_of(env)
    scenario = env["MEASURE_PIECE"]
    if scenario not in args.scenarios:
        raise Failure(f"{scenario} is no piece of this request")
    source = side_source(place, args)
    src = stage_source(place, source)
    program = PROGRAMS[args.program]
    where = f"{place.side}, {args.program}, {scenario}"
    pin = pinned(args.cpus)
    cache = place.shared / "cache"
    shutil.rmtree(cache, ignore_errors=True)
    out = place.shared / "program-out"
    try:
        if scenario == "cold-check":
            seconds, _ = run(pin + compile_argv(place.compiler, program, src, None, check=True), where)
            return {"wall": seconds, **{part: 0.0 for part, _ in REPORT_PARTS}}
        if scenario != "cold-build":
            kept = warm_cache(place, args, source, src)
            with step(f"{place.side}, the copy of the kept build"):
                shutil.copytree(kept, cache, symlinks=True)
        edits = edits_of(program, [scenario])
        context = Edited(src, edits[0], args.program) if edits else contextlib.nullcontext()
        with context:
            seconds, stdout = run(pin + compile_argv(place.compiler, program, src, args.fragments, cache=cache, out=out), where)
        report = parse_report(stdout)
        metrics = {"wall": seconds}
        for part, key in REPORT_PARTS:
            if key not in report:
                raise Failure(f"{where}: the build report has no {key}")
            metrics[part] = report[key] / 1000.0
        return metrics
    finally:
        shutil.rmtree(cache, ignore_errors=True)
        if out.exists():
            out.unlink()


# ----------------------------------------------------------------------------------------------------------------
# the phases of firn-bytes


def build_in_cache(place: Place, program: Program, src: Path, fragments, cache: Path, out: Path, where: str, sandbox) -> dict:
    """One build with a cache, and the bytes it wrote: the fragment text, the cache's new files and the program."""
    before = tree_files(cache) if cache.exists() else {}
    _, stdout = run(sandbox(compile_argv(place.compiler, program, src, fragments, cache=cache, out=out)), where)
    report = parse_report(stdout)
    return {
        "fragment_text": report.get("fragment_text_bytes", 0),
        "cache_written": written_bytes(before, tree_files(cache)),
        "program_bytes": out.stat().st_size,
    }


@accounted("firn-bytes", "prepare")
def prepare_bytes(env: dict, sandbox=in_own_pid_space) -> None:
    args = parse_arguments(env.get("MEASURE_ARGUMENTS", ""), "firn-bytes")
    place = place_of(env)
    note_compiler_build(env)
    wanted = (env.get("MEASURE_PIECES") or "").split() or pieces_of("firn-bytes", args)
    scenarios = {piece.partition(":")[0] for piece in wanted}
    source = side_source(place, args)
    check_edits(source.root, args.program, scenarios)
    src = stage_source(place, source)
    program = PROGRAMS[args.program]
    work = place.scratch / "work"
    shutil.rmtree(work, ignore_errors=True)
    work.mkdir(parents=True)
    values = {}
    base_work = place.shared / "base" / "kept"

    def keep(scenario: str, quantity_values: dict) -> None:
        for quantity, value in quantity_values.items():
            if f"{scenario}:{quantity}" in wanted:
                values[f"{scenario}:{quantity}"] = int(value)

    needs_cold = scenarios - {"ten-builds"}
    cold_cache = work / "cache-cold"
    if needs_cold:
        prog = work / "cold.prog"
        written = build_in_cache(place, program, src, args.fragments, cold_cache, prog, f"{place.side}, {args.program}, cold-build", sandbox)
        quantities = dict(written)
        if any(piece.startswith("cold-build:llvm") for piece in wanted):
            llvm = work / "cold.ll"
            run(sandbox(compile_argv(place.compiler, program, src, None, llvm=llvm)), f"{place.side}, {args.program}, cold-build llvm")
            quantities["llvm_bytes"] = llvm.stat().st_size
        else:
            llvm = None
        if place.side == "base":
            kept = place.scratch / "kept"
            shutil.rmtree(kept, ignore_errors=True)
            kept.mkdir()
            shutil.copy(prog, kept / "cold.prog")
            if llvm is not None:
                shutil.copy(llvm, kept / "cold.ll")
            quantities["llvm_differs"] = 0
            quantities["program_differs"] = 0
        else:
            for kind, path, quantity in (("cold.prog", prog, "program_differs"), ("cold.ll", llvm, "llvm_differs")):
                if path is None or f"cold-build:{quantity}" not in wanted:
                    continue
                if not (base_work / kind).exists():
                    raise Failure(f"{place.side}, {args.program}: the base's {kind} is not where the prepare phase of the base keeps it ({base_work})")
                quantities[quantity] = differing_bytes(path, base_work / kind)
        if "cold-build" in scenarios:
            keep("cold-build", quantities)
        for scenario in BYTES_SCENARIOS:
            if scenario in ("cold-build", "ten-builds") or scenario not in scenarios:
                continue
            cache = work / f"cache-{scenario}"
            with step(f"{place.side}, the copy of the build from nothing's cache for {scenario}"):
                shutil.copytree(cold_cache, cache, symlinks=True)
            edits = edits_of(program, [scenario])
            context = Edited(src, edits[0], args.program) if edits else contextlib.nullcontext()
            with context:
                made = build_in_cache(place, program, src, args.fragments, cache, work / f"{scenario}.prog", f"{place.side}, {args.program}, {scenario}", sandbox)
            keep(scenario, made)
            shutil.rmtree(cache)
    if "ten-builds" in scenarios:
        cache = work / "cache-growth"
        for number in range(1, GROWTH_BUILDS + 1):
            with Edited(src, growth_edit(program, number), args.program):
                run(
                    sandbox(compile_argv(place.compiler, program, src, args.fragments, cache=cache, out=work / "growth.prog")),
                    f"{place.side}, {args.program}, build {number} of the cache growth",
                )
        keep("ten-builds", {"cache_bytes": tree_bytes(cache), "thinlto_bytes": thinlto_bytes(cache)})
        shutil.rmtree(cache)
    shutil.rmtree(work, ignore_errors=True)
    missing = [piece for piece in wanted if piece not in values]
    if missing:
        raise Failure(f"{place.side}: no value was worked out for {', '.join(missing)}")
    (place.scratch / "bytes.json").write_text(json.dumps(values), encoding="utf-8")


@accounted("firn-bytes", "time")
def time_bytes(env: dict) -> dict:
    values = json.loads((Path(env["MEASURE_SCRATCH"]) / "bytes.json").read_text(encoding="utf-8"))
    piece = env["MEASURE_PIECE"]
    if piece not in values:
        raise Failure(f"{env['MEASURE_SIDE']}: the prepare phase worked out no value for {piece}")
    return {"bytes": values[piece]}


# ----------------------------------------------------------------------------------------------------------------
# the command line


def command_line(argv=None) -> int:
    argv = sys.argv[1:] if argv is None else argv
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("phase", nargs="?", choices=("pieces", "prepare", "time", "source"))
    parser.add_argument("target", nargs="?", help="the measurement of a phase, or the program `source` names")
    options = parser.parse_args(argv)
    try:
        if options.self_test:
            return self_test()
        if options.phase is None or options.target is None:
            parser.print_usage(sys.stderr)
            return 2
        env = dict(os.environ)
        if options.phase == "source":
            print(source_of(options.target, env.get("MEASURE_CANDIDATE", "")).root)
            return 0
        if options.target not in MEASURES:
            parser.error(f"argument target: invalid choice: {options.target!r} (choose from {', '.join(MEASURES)})")
        measure = options.target
        if options.phase == "pieces":
            for piece in pieces_of(measure, parse_arguments(env.get("MEASURE_ARGUMENTS", ""), measure)):
                print(piece)
        elif options.phase == "prepare":
            (prepare_build if measure == "firn-build" else prepare_bytes)(env)
        else:
            metrics = (time_build if measure == "firn-build" else time_bytes)(env)
            with open(env["MEASURE_ROWS"], "a", encoding="utf-8") as handle:
                for metric, value in metrics.items():
                    handle.write(f"{metric},{value!r}\n")
        return 0
    except Failure as why:
        print(f"measure-firn.py: {why}", file=sys.stderr)
        return 1


# ----------------------------------------------------------------------------------------------------------------
# self-test

REPO = Path(__file__).resolve().parent.parent

# A stand-in compiler: the bytes it writes follow the source and the path the graph is read at, as the real compiler's
# positions do, and it writes a record into the cache.
STAND_IN_COMPILER = r"""#!/usr/bin/env bash
out=; cache=; graph=; check=0; report=0; emit=0
while [ $# -gt 0 ]; do
  case $1 in
    -o) out=$2; shift ;;
    --cache) cache=$2; shift ;;
    --graph) graph=$2; shift ;;
    --entry|--fragments|--par-call-grain) shift ;;
    --check) check=1 ;;
    --report) report=1 ;;
    --emit-llvm) emit=1 ;;
  esac
  shift
done
src=$(dirname "$graph")
if grep -rq REJECTME "$src"; then echo "rejected: REJECTME" >&2; exit 1; fi
sum=$(find "$src" -type f | sort | xargs cat | cksum | cut -d' ' -f1)
if [ -n "$cache" ]; then
  mkdir -p "$cache/thinlto"
  [ -e "$cache/record-$sum" ] || echo "$sum" > "$cache/record-$sum"
  [ -e "$cache/thinlto/object-$sum" ] || echo "$sum" > "$cache/thinlto/object-$sum"
fi
if [ $emit = 1 ]; then echo "llvm $sum $graph" > "$out"; exit 0; fi
if [ $check = 1 ]; then [ $report = 1 ] && echo '{"verdict":"accepted"}'; echo "accepted"; exit 0; fi
echo "program $sum $graph" > "$out"
[ $report = 1 ] && echo '{"build":{"front_end_ms":10.0,"split_ms":1.5,"compile_ms":20.0,"link_ms":5.0,"fragment_text_bytes":7},"toolchain_facts":null}'
exit 0
"""


def write_firn_fixture(root: Path) -> None:
    """At `root`, the files of firn-test that the edits change, each holding the text its edits replace, once; and
    its graph. It is the stand-in compiler's whole source: the fit of the edits to the real pinned source is checked
    by `check_edits` against the fetched copy."""
    program = PROGRAMS["firn-test"]
    texts = {}
    for edit in list(program.edits.values()) + [growth_edit(program, 1)]:
        wanted = edit.file.removeprefix("firn/")
        if edit.old not in texts.setdefault(wanted, []):
            texts[wanted].append(edit.old)
    shutil.rmtree(root, ignore_errors=True)
    for file, olds in texts.items():
        (root / file).parent.mkdir(parents=True, exist_ok=True)
        (root / file).write_text("\n".join(olds) + "\n", encoding="utf-8")
    (root / "modules.wfg").write_text("pkg: [];\n\nentry firn = pkg::main;\n", encoding="utf-8")


class SelfTest(unittest.TestCase):
    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.tmp = Path(self._tmp.name)
        self.addCleanup(self._tmp.cleanup)
        self.compiler_text_ids = {}
        patch = mock.patch.dict(os.environ, {"MEASURE_CACHE_ROOT": str(self.tmp / "kept")})
        patch.start()
        self.addCleanup(patch.stop)
        # What the account prints on standard error is kept for the tests that read it.
        self.err = io.StringIO()
        quiet = mock.patch.object(sys, "stderr", self.err)
        quiet.start()
        self.addCleanup(quiet.stop)
        # The machine the tests run on may have no `taskset`.
        pin = mock.patch.object(sys.modules[__name__], "pinned", lambda cpus: [])
        pin.start()
        self.addCleanup(pin.stop)
        # Firn's source is a fixture holding the text of each of the edits, laid out where Firn's repository has it (under
        # firn/), so no test fetches. A test that changes the source changes this copy before the build reads it.
        self.firn_src = self.tmp / "firn-source"
        write_firn_fixture(self.firn_src)
        real_fetch = fetch_program
        self.real_fetch = real_fetch

        def fetch(name, dest, pins):
            if name != "firn-test":
                return real_fetch(name, dest, pins)
            if dest.exists():
                shutil.rmtree(dest)
            dest.mkdir(parents=True)
            copy_tree(self.firn_src, dest / "firn")

        fetching = mock.patch.object(sys.modules[__name__], "fetch_program", fetch)
        fetching.start()
        self.addCleanup(fetching.stop)

    def candidate(self) -> Path:
        """A candidate checkout holding a pin file."""
        root = self.tmp / "candidate"
        if not root.exists():
            (root / ".github").mkdir(parents=True)
            shutil.copy(REPO / ".github" / "measure-programs.pin", root / ".github" / "measure-programs.pin")
        return root

    def stand_in(self, where: Path) -> Path:
        where.parent.mkdir(parents=True, exist_ok=True)
        where.write_text(STAND_IN_COMPILER)
        where.chmod(0o755)
        return where

    def side(self, name: str, arguments: str, pieces: str = "", compiler_text: str = STAND_IN_COMPILER, program: str = "firn-test") -> dict:
        """The environment of one side of a run, whose compiler tree holds the stand-in compiler."""
        scratch = self.tmp / "scratch" / "m" / name
        scratch.mkdir(parents=True, exist_ok=True)
        compiler_id = self.compiler_text_ids.setdefault(compiler_text, len(self.compiler_text_ids))
        tree = self.tmp / "trees" / f"tree-{name}-{compiler_id}" / "tree"
        compiler = tree / "compiler" / "target" / "gate" / "whitefootc"
        compiler.parent.mkdir(parents=True, exist_ok=True)
        compiler.write_text(compiler_text)
        compiler.chmod(0o755)
        (scratch / "compiler-tree").write_text(str(tree))
        return {
            "MEASURE_SIDE": name,
            "MEASURE_SCRATCH": str(scratch),
            "MEASURE_ARGUMENTS": arguments,
            "MEASURE_CANDIDATE": str(self.candidate()),
            "MEASURE_PIECES": pieces,
        }

    # arguments and pieces
    def test_arguments_default_and_accepted(self):
        got = parse_arguments("", "firn-build")
        self.assertEqual((got.program, got.cpus, got.scenarios), ("firn-test", 4, ("cold-check",)))
        self.assertEqual(parse_arguments("cpus=1", "firn-build").cpus, 1)
        got = parse_arguments("program=halo-e2e fragments=function scenarios=edit-line,none cpus=4", "firn-build")
        self.assertEqual((got.program, got.fragments, got.scenarios, got.cpus), ("halo-e2e", "function", ("none", "edit-line"), 4))
        self.assertEqual(parse_arguments("program=firn-test", "firn-bytes").program, "firn-test")
        self.assertEqual(parse_arguments("", "firn-bytes").scenarios, DEFAULT_BYTES_SCENARIOS)
        self.assertEqual(DEFAULT_BYTES_SCENARIOS, tuple(name for name in BYTES_SCENARIOS if name != "ten-builds"))
        self.assertNotIn("ten-builds", DEFAULT_BYTES_SCENARIOS)
        self.assertEqual(parse_arguments("scenarios=ten-builds", "firn-bytes").scenarios, ("ten-builds",))
        got = parse_arguments("program=snowghost", "firn-build")
        self.assertEqual((got.program, got.scenarios), ("snowghost", ("cold-check",)))
        self.assertEqual(parse_arguments("program=snowghost scenarios=cold-build,none", "firn-build").scenarios, ("cold-build", "none"))
        self.assertEqual(parse_arguments("program=snowghost scenarios=cold-build", "firn-bytes").scenarios, ("cold-build",))

    def test_arguments_refused(self):
        for text in ("cpus=2", "cpus=0", "cpus=x", "cpus=1 cpus=4", "scenarios=nothing", "scenarios=none,none", "scenarios=ten-builds",
                     "program=other", "program=", "program=apps-firn", "fragments=all", "stray", "par", "pairs=3"):
            with self.assertRaises(Failure, msg=text):
                parse_arguments(text, "firn-build")
        for text in ("cpus=1", "scenarios=cold-check", "scenarios=", "pairs=3", "program=apps-firn"):
            with self.assertRaises(Failure, msg=text):
                parse_arguments(text, "firn-bytes")
        # Snowghost's program has no edits, so every scenario that edits is refused for it, the default of `firn-bytes`
        # included.
        for text in ("program=snowghost scenarios=edit-line", "program=snowghost scenarios=cold-build,edit-function-body"):
            with self.assertRaisesRegex(Failure, "has no edit for the scenario", msg=text):
                parse_arguments(text, "firn-build")
        for text in ("program=snowghost", "program=snowghost scenarios=ten-builds", "program=snowghost scenarios=none,edit-doc-body"):
            with self.assertRaisesRegex(Failure, "has no edit for the scenario", msg=text):
                parse_arguments(text, "firn-bytes")
        with self.assertRaises(Failure):
            parse_arguments("", "rust-build")

    def test_pieces_of_firn_build_are_its_scenarios(self):
        self.assertEqual(pieces_of("firn-build", parse_arguments("scenarios=cold-build,none", "firn-build")), ["cold-build", "none"])

    def test_pieces_of_firn_bytes_have_only_the_quantities_a_scenario_has(self):
        self.assertNotIn("ten-builds:cache_bytes", pieces_of("firn-bytes", parse_arguments("", "firn-bytes")))
        pieces = pieces_of("firn-bytes", parse_arguments(self.ALL_BYTES, "firn-bytes"))
        self.assertEqual(len(pieces), len(set(pieces)))
        self.assertIn("cold-build:llvm_differs", pieces)
        self.assertIn("ten-builds:thinlto_bytes", pieces)
        for piece in pieces:
            scenario, _, quantity = piece.partition(":")
            if scenario != "cold-build":
                self.assertNotIn("differs", quantity, piece)
                self.assertNotIn("llvm", quantity, piece)
            if scenario != "ten-builds":
                self.assertNotIn("cache_bytes", quantity, piece)

    # the pins
    def test_pins(self):
        good = ("# c\nfirn-test https://example.org/f " + "a" * 40 + "\nhalo-e2e https://example.org/h " + "b" * 40
                + "\nsnowghost https://example.org/s " + "d" * 40 + "\n")
        self.assertEqual(parse_pins(good)["halo-e2e"], ("https://example.org/h", "b" * 40))
        for bad in (good + "apps-firn https://x " + "c" * 40, good.replace("a" * 40, "a" * 39), good.replace("https", "http"),
                    good + "firn-test https://x " + "c" * 40, "firn-test https://x " + "c" * 40 + "\n", good + "word\n"):
            with self.assertRaises(Failure, msg=bad):
                parse_pins(bad)

    def test_the_pin_file_of_the_repository_is_well_formed(self):
        parse_pins((REPO / ".github" / "measure-programs.pin").read_text())

    # the edits
    def test_edit_needs_one_match(self):
        root = self.tmp / "src"
        root.mkdir()
        (root / "f").write_text("a b a")
        with self.assertRaisesRegex(Failure, "2 times"):
            apply_edit(root, Edit("f", "a", "c"), "p")
        with self.assertRaisesRegex(Failure, "0 times"):
            apply_edit(root, Edit("f", "z", "c"), "p")
        with self.assertRaisesRegex(Failure, "no file"):
            apply_edit(root, Edit("g", "a", "c"), "p")
        with Edited(root, Edit("f", "b", "c"), "p"):
            self.assertEqual((root / "f").read_text(), "a c a")
        self.assertEqual((root / "f").read_text(), "a b a")

    def test_the_growth_edit_gives_other_text_each_build(self):
        for name, program in PROGRAMS.items():
            if program.growth is None:
                continue
            texts = {growth_edit(program, n).new for n in range(1, GROWTH_BUILDS + 1)}
            self.assertEqual(len(texts), GROWTH_BUILDS, name)

    def test_check_edits_refuses_a_source_the_edits_do_not_fit(self):
        root = self.tmp / "firn"
        write_firn_fixture(root / "firn")
        check_edits(root, "firn-test", BUILD_SCENARIOS + ("ten-builds",))
        path = root / "firn" / "bytes" / "bytes.wf"
        path.write_text(path.read_text().replace("if length <= 24_u64 {", "if length <= 25_u64 {"))
        with self.assertRaisesRegex(Failure, "0 times in firn/bytes/bytes.wf"):
            check_edits(root, "firn-test", ("edit-line",))
        check_edits(root, "firn-test", ("none", "cold-check"))

    # bytes
    def test_differing_bytes(self):
        a, b = self.tmp / "a", self.tmp / "b"
        a.write_bytes(b"abcdef")
        b.write_bytes(b"abcdef")
        self.assertEqual(differing_bytes(a, b), 0)
        b.write_bytes(b"abXdeY")
        self.assertEqual(differing_bytes(a, b), 2)
        b.write_bytes(b"abcdefgh")
        self.assertEqual(differing_bytes(a, b), 2)
        b.write_bytes(b"abc")
        self.assertEqual(differing_bytes(a, b), 3)
        a.write_bytes(b"x" * (CHUNK + 5))
        b.write_bytes(b"x" * (CHUNK + 4) + b"y")
        self.assertEqual(differing_bytes(a, b), 1)

    def test_written_bytes_counts_new_and_changed_files_and_not_untouched_ones(self):
        root = self.tmp / "cache"
        root.mkdir()
        (root / "kept").write_bytes(b"1" * 10)
        (root / "changed").write_bytes(b"2" * 20)
        before = tree_files(root)
        self.assertEqual(written_bytes(before, tree_files(root)), 0)
        os.utime(root / "changed", ns=(1, 1))
        (root / "changed").write_bytes(b"3" * 21)
        (root / "new").write_bytes(b"4" * 7)
        self.assertEqual(written_bytes(before, tree_files(root)), 21 + 7)
        self.assertEqual(tree_bytes(root), 10 + 21 + 7)

    def test_thinlto_bytes_counts_files_in_a_thinlto_directory_only(self):
        root = self.tmp / "cache"
        (root / "a" / "thinlto").mkdir(parents=True)
        (root / "thinlto-ish").write_bytes(b"1" * 100)
        (root / "a" / "thinlto" / "x").write_bytes(b"2" * 5)
        (root / "a" / "y").write_bytes(b"3" * 9)
        self.assertEqual(thinlto_bytes(root), 5)

    def test_report(self):
        self.assertEqual(parse_report('x\n{"build":{"link_ms":1.5},"toolchain_facts":null}\n')["link_ms"], 1.5)
        with self.assertRaises(Failure):
            parse_report('{"verdict":"accepted"}')

    def test_fetch_program_takes_the_pinned_commit_and_leaves_no_git(self):
        origin = self.tmp / "origin"
        origin.mkdir()

        def git(*words):
            done = subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@example.org", *words], cwd=origin,
                                  capture_output=True, text=True, check=True)
            return done.stdout.strip()

        git("init", "-q")
        (origin / "one").write_text("1")
        git("add", ".")
        git("commit", "-q", "-m", "one")
        first = git("rev-parse", "HEAD")
        (origin / "two").write_text("2")
        git("add", ".")
        git("commit", "-q", "-m", "two")
        dest = self.tmp / "program"
        # The sandbox of some machines allows no transport; a local path is the `file` one.
        with mock.patch.dict(os.environ, {"GIT_ALLOW_PROTOCOL": "file"}):
            account = Account("firn-build", "base", "prepare", "", self.tmp)
            with mock.patch.object(sys.modules[__name__], "ACCOUNT", account):
                fetch_program("halo-e2e", dest, {"halo-e2e": (str(origin), first)})
            self.assertEqual(sorted(path.name for path in dest.iterdir()), ["one"])
            # Each git command of the fetch is a step of the account.
            self.assertEqual([step_.what for step_ in account.steps], ["halo-e2e: git init -q", "halo-e2e: git fetch -q", "halo-e2e: git checkout -q"])
            with self.assertRaisesRegex(Failure, "halo-e2e: git fetch"):
                fetch_program("halo-e2e", dest, {"halo-e2e": (str(origin), "0" * 40)})
            # The kept copy is fetched once for the machine and found again.
            pins = {"halo-e2e": (str(origin), first)}
            one = program_source("halo-e2e", pins, self.tmp / "kept")
            self.assertEqual(sorted(path.name for path in one.root.iterdir()), ["one"])
            (one.root / "one").write_text("changed in place")
            again = program_source("halo-e2e", pins, self.tmp / "kept")
            self.assertEqual(again.root, one.root)
            self.assertEqual((again.root / "one").read_text(), "changed in place")

    def test_fetch_program_fetches_firn_test_with_its_submodule_and_leaves_no_git(self):
        # setUp replaces the fetch of firn-test with the fixture, so this test calls the real fetch. Its
        # submodule's source is a local path, which git refuses unless the file protocol is allowed by configuration.
        allowed = {"GIT_CONFIG_COUNT": "1", "GIT_CONFIG_KEY_0": "protocol.file.allow", "GIT_CONFIG_VALUE_0": "always",
                   "GIT_ALLOW_PROTOCOL": "file"}
        with mock.patch.dict(os.environ, allowed):
            halo, origin = self.tmp / "halo", self.tmp / "firn"
            halo.mkdir()
            origin.mkdir()

            def git(where, *words):
                done = subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@example.org", *words], cwd=where,
                                      capture_output=True, text=True, check=True)
                return done.stdout.strip()

            git(halo, "init", "-q")
            (halo / "halo.wf").write_text("halo")
            git(halo, "add", ".")
            git(halo, "commit", "-q", "-m", "halo")
            git(origin, "init", "-q")
            (origin / "firn").mkdir()
            (origin / "firn" / "modules.wfg").write_text("modules")
            git(origin, "add", ".")
            git(origin, "commit", "-q", "-m", "firn")
            git(origin, "submodule", "add", "-q", str(halo), "deps/halo-wf")
            git(origin, "commit", "-q", "-m", "firn with halo")
            commit = git(origin, "rev-parse", "HEAD")
            dest = self.tmp / "program"
            self.real_fetch("firn-test", dest, {"firn-test": (str(origin), commit)})
            self.assertEqual((dest / "firn" / "modules.wfg").read_text(), "modules")
            self.assertEqual((dest / "deps" / "halo-wf" / "halo.wf").read_text(), "halo")
            self.assertEqual(list(dest.rglob(".git")), [])

    # the kept build from nothing
    def test_the_kept_build_is_named_by_compiler_program_commit_and_split(self):
        with mock.patch("builtins.hash", return_value=632):
            place = place_of(self.side("base", "program=firn-test"))
            other_text = STAND_IN_COMPILER + "# other\n"
            other = place_of(self.side("base", "program=firn-test", compiler_text=other_text))
            self.assertNotEqual(place.tree, other.tree)
            self.assertEqual(place.compiler.read_text(encoding="utf-8"), STAND_IN_COMPILER)
            self.assertEqual(other.compiler.read_text(encoding="utf-8"), other_text)
            repeated = place_of(self.side("base", "program=firn-test", compiler_text=STAND_IN_COMPILER))
        self.assertEqual(place.compiler.read_text(encoding="utf-8"), STAND_IN_COMPILER)
        self.assertEqual(place.tree, repeated.tree)
        args = parse_arguments("program=firn-test", "firn-build")
        key = warm_key(place, args, Source(Path("."), "a" * 40))
        self.assertNotEqual(key, warm_key(place, args, Source(Path("."), "b" * 40)))
        self.assertNotEqual(key, warm_key(place, args._replace(fragments="function"), Source(Path("."), "a" * 40)))
        self.assertNotEqual(key, warm_key(place, args._replace(program="halo-e2e"), Source(Path("."), "a" * 40)))
        self.assertNotEqual(key, warm_key(other, args, Source(Path("."), "a" * 40)))
        # base and twin hold one compiler tree, so they share the kept build.
        self.assertEqual(key, warm_key(place._replace(side="twin"), args, Source(Path("."), "a" * 40)))

    # the pinned source for the scripts that build or check firn-test themselves
    def test_source_gives_the_directory_of_the_pinned_program_and_keeps_it(self):
        candidate = self.candidate()
        source = source_of("firn-test", str(candidate))
        self.assertEqual(source.ident, read_pins(candidate)["firn-test"][1])
        self.assertTrue((source.root / "firn" / "modules.wfg").is_file())
        self.assertEqual(source_of("firn-test", str(candidate)).root, source.root)
        with self.assertRaisesRegex(Failure, "other is no program"):
            source_of("other", str(candidate))
        with self.assertRaisesRegex(Failure, "MEASURE_CANDIDATE names no checkout"):
            source_of("firn-test", "")

    def test_the_command_line_prints_the_source_directory_and_nothing_else(self):
        with mock.patch.dict(os.environ, {"MEASURE_CANDIDATE": str(self.candidate())}):
            with open(self.tmp / "out", "w") as written, contextlib.redirect_stdout(written):
                self.assertEqual(command_line(["source", "firn-test"]), 0)
            printed = (self.tmp / "out").read_text()
            self.assertEqual(printed, str(source_of("firn-test", str(self.candidate())).root) + "\n")
            with open(self.tmp / "err", "w") as written, contextlib.redirect_stderr(written):
                self.assertEqual(command_line(["source", "other"]), 1)
                with self.assertRaises(SystemExit):
                    command_line(["prepare", "other"])
        with mock.patch.dict(os.environ, {"MEASURE_CANDIDATE": ""}):
            with open(self.tmp / "err", "w") as written, contextlib.redirect_stderr(written):
                self.assertEqual(command_line(["source", "firn-test"]), 1)

    def test_trim_keeps_the_newest_finished_entries(self):
        directory = self.tmp / "entries"
        for number in range(5):
            entry = directory / str(number)
            entry.mkdir(parents=True)
            (entry / "done").touch()
            os.utime(entry / "done", ns=(number + 1, number + 1))
        (directory / "unfinished").mkdir()
        trim(directory, 2)
        self.assertEqual(sorted(path.name for path in directory.iterdir()), ["3", "4"])

    # a whole firn-build, with the stand-in compiler
    def test_prepare_and_time_give_one_fixed_set_of_metrics(self):
        env = self.side("base", "program=firn-test scenarios=" + ",".join(BUILD_SCENARIOS[1:]), pieces=" ".join(BUILD_SCENARIOS[1:]))
        prepare_build(env)
        for scenario in BUILD_SCENARIOS[1:]:
            metrics = time_build(dict(env, MEASURE_PIECE=scenario))
            self.assertEqual(tuple(metrics), BUILD_METRICS, scenario)
            self.assertGreater(metrics["wall"], 0)
        edited = time_build(dict(env, MEASURE_PIECE="edit-line"))
        self.assertAlmostEqual(edited["link"], 0.005)
        self.assertAlmostEqual(edited["clang"], 0.02)
        self.assertEqual(time_build(dict(env, MEASURE_PIECE="cold-check"))["clang"], 0.0)

    def test_time_build_writes_the_cold_build_only_when_asked(self):
        env = self.side("base", "program=firn-test scenarios=cold-build,edit-doc-body", pieces="cold-build edit-doc-body")
        prepare_build(env)
        self.assertEqual(tuple(time_build(dict(env, MEASURE_PIECE="cold-build"))), BUILD_METRICS)
        self.assertEqual(tuple(time_build(dict(env, MEASURE_PIECE="edit-doc-body"))), BUILD_METRICS)
        with self.assertRaisesRegex(Failure, "no piece of this request"):
            time_build(dict(env, MEASURE_PIECE="none"))

    def test_time_build_leaves_the_source_and_the_kept_build_as_it_found_them(self):
        env = self.side("base", "program=firn-test scenarios=none,edit-line", pieces="edit-line none")
        prepare_build(env)
        warm = next((self.tmp / "kept" / "warm").iterdir()) / "cache"
        before = tree_files(warm)
        for scenario in ("edit-line", "none"):
            time_build(dict(env, MEASURE_PIECE=scenario))
        self.assertEqual(tree_files(warm), before)
        shared = Path(env["MEASURE_SCRATCH"]).parent
        self.assertEqual(tree_bytes(shared / "src"), tree_bytes(self.firn_src))

    def test_the_second_slice_uses_the_kept_build_and_builds_nothing_from_nothing(self):
        env = self.side("base", "program=firn-test scenarios=none", pieces="none")
        prepare_build(env)
        warm = next((self.tmp / "kept" / "warm").iterdir())
        stamp = (warm / "done").stat().st_mtime_ns
        shutil.rmtree(Path(env["MEASURE_SCRATCH"]).parent / "src")
        compiler = place_of(env).compiler
        # A compiler that makes no build at all: the prepare phase of a later slice only checks, and takes the kept
        # build from nothing, so it builds nothing from nothing.
        compiler.write_text("#!/usr/bin/env bash\ncase \" $* \" in *' --check '*) echo accepted; exit 0;; esac\necho 'a build was made' >&2\nexit 1\n")
        prepare_build(env)
        self.assertGreaterEqual((warm / "done").stat().st_mtime_ns, stamp)

    def test_prepare_says_which_side_the_compiler_refused(self):
        env = self.side("candidate", "program=firn-test scenarios=none", pieces="none")
        (self.firn_src / "bytes" / "bytes.wf").write_text("REJECTME")
        with self.assertRaisesRegex(Failure, r"(?s)candidate, firn-test, a trial check: the compiler exited with 1.*REJECTME"):
            prepare_build(env)

    def test_prepare_refuses_a_source_the_edits_do_not_fit(self):
        env = self.side("base", "program=firn-test scenarios=edit-line", pieces="edit-line")
        path = self.firn_src / "bytes" / "bytes.wf"
        path.write_text(path.read_text().replace("if length <= 24_u64 {", "if length <= 25_u64 {"))
        with self.assertRaisesRegex(Failure, "0 times in firn/bytes/bytes.wf"):
            prepare_build(env)

    def test_time_build_says_which_build_the_compiler_refused(self):
        env = self.side("base", "program=firn-test scenarios=cold-build", pieces="cold-build")
        prepare_build(env)
        # The downstream source is kept once fetched: the change goes into the kept copy the time phase reads.
        kept = next((self.tmp / "kept" / "downstream").glob("firn-test-*"))
        (kept / "source" / "firn" / "bytes" / "bytes.wf").write_text("REJECTME")
        with self.assertRaisesRegex(Failure, r"(?s)base, firn-test, cold-build: the compiler exited with 1.*REJECTME"):
            time_build(dict(env, MEASURE_PIECE="cold-build"))

    def test_the_compiler_a_side_lost_stops_the_time_phase(self):
        env = self.side("base", "program=firn-test scenarios=none", pieces="none")
        prepare_build(env)
        shutil.rmtree(place_of(env).tree)
        with self.assertRaisesRegex(Failure, "is gone"):
            time_build(dict(env, MEASURE_PIECE="none"))

    # the account of the seconds
    def account_rows(self, env: dict) -> list:
        """The rows of `steps.tsv` of the slice the environment's side works in."""
        rows = []
        for line in (Path(env["MEASURE_SCRATCH"]).parent / "details" / "steps.tsv").read_text(encoding="utf-8").splitlines():
            side, phase, call, what, wall, cpu, parts = line.split("\t")
            rows.append({"side": side, "phase": phase, "call": call, "what": what, "wall": float(wall), "cpu": float(cpu) if cpu else None, "parts": parts})
        return rows

    def test_the_account_has_a_row_for_each_step_of_a_prepare_and_of_a_time_call(self):
        env = dict(self.side("base", "program=firn-test scenarios=edit-doc-body", pieces="edit-doc-body"), MEASURE_FIRN_COMPILER_SECONDS="123")
        with mock.patch.object(sys.modules[__name__], "time", wraps=time) as clock:
            clock.monotonic.side_effect = [0, 0, 0.006, 0.006, 0.012, 0.012, 0.018, 0.018]
            prepare_build(env)
        prepare = [row for row in self.account_rows(env) if row["phase"] == "prepare"]
        self.assertEqual({row["side"] for row in prepare}, {"base"})
        self.assertEqual(
            [row["what"] for row in prepare],
            ["base, the compiler of the side: build, or the finding of the kept one", "base, the copy of the source",
             "base, firn-test, a trial check", "base, firn-test, the build from nothing that the rebuilds start from", "the whole call"],
        )
        self.assertEqual([row["wall"] for row in prepare], [123.0, 0.006, 0.006, 0.006, 0.018])
        self.assertEqual(prepare[3]["parts"], "front_end=0.010 split=0.002 clang=0.020 link=0.005")
        # The whole call holds each timed step before it.
        for row in prepare[1:-1]:
            self.assertGreaterEqual(prepare[-1]["wall"], row["wall"])
        self.assertIn("measure-firn: base, prepare: base, firn-test, a trial check".replace("base, firn-test", "firn-test"), self.err.getvalue())

        time_build(dict(env, MEASURE_ROUND="2", MEASURE_PIECE="edit-doc-body"))
        called = [row for row in self.account_rows(env) if row["phase"] == "time"]
        self.assertEqual({row["call"] for row in called}, {"round 2, edit-doc-body"})
        self.assertEqual(
            [row["what"] for row in called],
            ["base, the copy of the source", "base, firn-test, the build from nothing that the rebuilds start from: kept, not built",
             "base, the copy of the kept build", "base, firn-test, edit-doc-body", "the whole call"],
        )
        self.assertGreaterEqual(called[-1]["wall"], called[3]["wall"])
        self.assertIn("measure-firn: base, time, round 2, edit-doc-body: the whole call: ", self.err.getvalue())

    def test_the_account_notes_a_build_a_compiler_refused_and_the_call_that_raised(self):
        env = self.side("candidate", "program=firn-test scenarios=none", pieces="none")
        (self.firn_src / "bytes" / "bytes.wf").write_text("REJECTME")
        with self.assertRaises(Failure):
            prepare_build(env)
        self.assertEqual([row["what"] for row in self.account_rows(env)][-2:], ["candidate, firn-test, a trial check", "the whole call"])

    def test_the_account_of_firn_bytes_has_a_row_for_each_run_of_the_compiler(self):
        arguments = "program=firn-test scenarios=cold-build,edit-line,ten-builds"
        env = self.side("base", arguments, pieces=" ".join(pieces_of("firn-bytes", parse_arguments(arguments, "firn-bytes"))))
        with mock.patch.object(sys.modules[__name__], "GROWTH_BUILDS", 3):
            prepare_bytes(env, sandbox=lambda argv: argv)
        runs = [row for row in self.account_rows(env) if row["cpu"] is not None]
        # One build from nothing, one `--emit-llvm`, one rebuild and the three builds of the shortened growth series.
        self.assertEqual(len(runs), 6)
        self.assertEqual(len([row for row in runs if "of the cache growth" in row["what"]]), 3)
        self.assertEqual(self.account_rows(env)[-1]["what"], "the whole call")
        copies = [row["what"] for row in self.account_rows(env) if "the copy of the build from nothing's cache" in row["what"]]
        self.assertEqual(len(copies), 1)
        time_bytes(dict(env, MEASURE_ROUND="1", MEASURE_PIECE="edit-line:program_bytes"))
        self.assertEqual([row["what"] for row in self.account_rows(env) if row["phase"] == "time"], ["the whole call"])

    def test_a_run_notes_the_processor_seconds_of_the_compiler_and_not_its_waiting(self):
        account = Account("firn-build", "base", "prepare", "", self.tmp)
        busy = "import time\nstart = time.process_time()\nwhile time.process_time() - start < 0.1:\n    pass\n"
        with mock.patch.object(sys.modules[__name__], "ACCOUNT", account):
            run(["sleep", "0.1"], "base, a sleeper")
            run([sys.executable, "-c", busy], "base, a busy one")
            run(["bash", "-c", "sleep 0.1 & sleep 0.1 & wait"], "base, children")
        sleeper, busy_one, children = account.steps
        self.assertGreaterEqual(sleeper.wall, 0.1)
        self.assertLess(sleeper.cpu, 0.05)
        self.assertGreater(busy_one.cpu, 0.08)
        self.assertLess(busy_one.cpu, busy_one.wall + 0.05)
        # Children of the compiler count, and what they wait for does not.
        self.assertLess(children.cpu, 0.05)

    def test_the_compiler_seconds_the_wrapper_gives_are_a_number_of_seconds(self):
        env = self.side("base", "program=firn-test scenarios=none", pieces="none")
        for text in ("soon", "-1", "nan", ""):
            with self.assertRaisesRegex(Failure, "not a number of seconds", msg=text):
                prepare_build(dict(env, MEASURE_FIRN_COMPILER_SECONDS=text))
        prepare_build(env)

    def test_a_prepare_call_appends_its_steps_to_the_step_summary_and_a_time_call_does_not(self):
        summary = self.tmp / "summary.md"
        env = dict(self.side("base", "program=firn-test scenarios=none", pieces="none"), GITHUB_STEP_SUMMARY=str(summary))
        prepare_build(env)
        written = summary.read_text(encoding="utf-8")
        self.assertIn("### firn-build, base, prepare\n", written)
        self.assertIn("| step | wall s | cpu s | parts s |", written)
        for what in ("base, firn-test, a trial check", "the whole call"):
            self.assertIn(f"| {what} |", written)
        prepare_build(env)
        self.assertEqual(summary.read_text(encoding="utf-8").count("### firn-build, base, prepare"), 2)
        time_build(dict(env, MEASURE_ROUND="1", MEASURE_PIECE="none"))
        self.assertEqual(summary.read_text(encoding="utf-8").count("### "), 2)

    def test_a_prepare_call_that_raised_still_writes_its_steps_to_the_step_summary(self):
        summary = self.tmp / "summary.md"
        env = dict(self.side("candidate", "program=firn-test scenarios=none", pieces="none"), GITHUB_STEP_SUMMARY=str(summary))
        (self.firn_src / "bytes" / "bytes.wf").write_text("REJECTME")
        with self.assertRaises(Failure):
            prepare_build(env)
        self.assertIn("| candidate, firn-test, a trial check |", summary.read_text(encoding="utf-8"))

    def test_without_a_step_summary_nothing_is_written_and_an_unwritable_one_does_not_fail_the_call(self):
        env = self.side("base", "program=firn-test scenarios=none", pieces="none")
        self.assertNotIn("GITHUB_STEP_SUMMARY", env)
        account = Account("firn-build", "base", "prepare", "", self.tmp)
        account.steps.append(Step("a step", 1.0, None, {}))
        empty = self.tmp / "empty"
        empty.mkdir()
        here = os.getcwd()
        os.chdir(empty)
        try:
            for given in ({}, {"GITHUB_STEP_SUMMARY": ""}):
                write_summary(given, account)
                prepare_build(dict(env, **given))
        finally:
            os.chdir(here)
        self.assertEqual(list(empty.iterdir()), [])
        prepare_build(dict(env, GITHUB_STEP_SUMMARY=str(self.tmp / "missing" / "summary.md")))
        self.assertIn("the step summary could not be written", self.err.getvalue())

    # a whole firn-bytes, with the stand-in compiler
    ALL_BYTES = "program=firn-test scenarios=" + ",".join(BYTES_SCENARIOS)

    def bytes_of(self, side: str, arguments: str = ALL_BYTES, compiler_text: str = STAND_IN_COMPILER) -> dict:
        args = parse_arguments(arguments, "firn-bytes")
        env = self.side(side, arguments, pieces=" ".join(pieces_of("firn-bytes", args)), compiler_text=compiler_text)
        prepare_bytes(env, sandbox=lambda argv: argv)
        values = {}
        for piece in pieces_of("firn-bytes", args):
            values[piece] = time_bytes(dict(env, MEASURE_PIECE=piece))["bytes"]
        return values

    def test_bytes_of_one_side_are_the_pieces_and_nothing_else(self):
        values = self.bytes_of("base")
        self.assertEqual(sorted(values), sorted(pieces_of("firn-bytes", parse_arguments(self.ALL_BYTES, "firn-bytes"))))
        self.assertTrue(all(isinstance(value, int) and value >= 0 for value in values.values()))
        # The stand-in reports 7 bytes of fragment text for each build, which `none` too counts.
        self.assertEqual(values["none:fragment_text"], 7)
        self.assertGreater(values["cold-build:cache_written"], 0)
        self.assertGreater(values["none:program_bytes"], 0)
        self.assertGreater(values["cold-build:llvm_bytes"], 0)
        self.assertEqual(values["cold-build:llvm_differs"], 0)
        self.assertEqual(values["cold-build:program_differs"], 0)
        self.assertGreater(values["ten-builds:cache_bytes"], values["cold-build:cache_written"])
        self.assertGreater(values["ten-builds:thinlto_bytes"], 0)

    # The two tests below read only the `cold-build` pieces, which no other scenario changes, so they build only that
    # scenario: the other scenarios of a side are checked whole by the test above.
    COLD_ONLY = "program=firn-test scenarios=cold-build"

    def test_bytes_a_side_with_the_same_compiler_does_not_differ_from_the_base(self):
        self.bytes_of("base", self.COLD_ONLY)
        twin = self.bytes_of("twin", self.COLD_ONLY)
        self.assertEqual(twin["cold-build:llvm_differs"], 0)
        self.assertEqual(twin["cold-build:program_differs"], 0)

    def test_bytes_a_side_with_another_compiler_differs_where_it_writes_other_bytes(self):
        self.bytes_of("base", self.COLD_ONLY)
        other = STAND_IN_COMPILER.replace('echo "program $sum $graph"', 'echo "program changed $sum $graph"')
        candidate = self.bytes_of("candidate", self.COLD_ONLY, compiler_text=other)
        self.assertEqual(candidate["cold-build:llvm_differs"], 0)
        self.assertGreater(candidate["cold-build:program_differs"], 0)
        other = STAND_IN_COMPILER.replace('echo "llvm $sum $graph"', 'echo "llvm other $sum $graph"')
        candidate = self.bytes_of("candidate", self.COLD_ONLY, compiler_text=other)
        self.assertGreater(candidate["cold-build:llvm_differs"], 0)

    def test_bytes_without_a_base_say_so(self):
        with self.assertRaisesRegex(Failure, "the base's cold.prog is not where"):
            self.bytes_of("candidate")

    def test_bytes_take_only_the_scenarios_asked_for(self):
        values = self.bytes_of("base", "program=firn-test scenarios=edit-doc-body,ten-builds")
        self.assertEqual(sorted(values), sorted(["edit-doc-body:fragment_text", "edit-doc-body:cache_written", "edit-doc-body:program_bytes",
                                                  "ten-builds:cache_bytes", "ten-builds:thinlto_bytes"]))

    def test_bytes_without_bwrap_say_what_to_install(self):
        with mock.patch.object(shutil, "which", return_value=None):
            with self.assertRaisesRegex(Failure, "no bwrap"):
                in_own_pid_space(["x"])

    def test_the_time_phase_of_bytes_refuses_a_piece_it_has_no_value_for(self):
        env = self.side("base", "program=firn-test")
        scratch = Path(env["MEASURE_SCRATCH"])
        (scratch.parent / "details").mkdir()
        (scratch / "bytes.json").write_text(json.dumps({"none:program_bytes": 3}))
        self.assertEqual(time_bytes(dict(env, MEASURE_PIECE="none:program_bytes")), {"bytes": 3})
        with self.assertRaisesRegex(Failure, "no value"):
            time_bytes(dict(env, MEASURE_PIECE="none:fragment_text"))

    def test_the_command_line_writes_metrics_and_pieces(self):
        env = self.side("base", "program=firn-test scenarios=none", pieces="none")
        with mock.patch.dict(os.environ, env):
            buffer = self.tmp / "rows"
            buffer.touch()
            self.assertEqual(command_line(["prepare", "firn-build"]), 0)
            with mock.patch.dict(os.environ, {"MEASURE_PIECE": "none", "MEASURE_ROWS": str(buffer)}):
                self.assertEqual(command_line(["time", "firn-build"]), 0)
            self.assertEqual([line.split(",")[0] for line in buffer.read_text().splitlines()], list(BUILD_METRICS))
            with open(self.tmp / "pieces", "w") as written, contextlib.redirect_stdout(written):
                self.assertEqual(command_line(["pieces", "firn-build"]), 0)
            self.assertEqual((self.tmp / "pieces").read_text().split(), ["none"])
            with mock.patch.dict(os.environ, {"MEASURE_ARGUMENTS": "pairs=3"}), open(self.tmp / "err", "w") as written, contextlib.redirect_stderr(written):
                self.assertEqual(command_line(["pieces", "firn-build"]), 1)


def self_test() -> int:
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(SelfTest)
    result = unittest.TextTestRunner(stream=sys.stderr, verbosity=1).run(suite)
    return 0 if result.wasSuccessful() else 1


if __name__ == "__main__":
    sys.exit(command_line())
