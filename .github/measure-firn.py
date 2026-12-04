#!/usr/bin/env python3
"""The compiler's build seconds and build bytes on a Whitefoot program: what the measurements `firn-build` and
`firn-bytes` run (`wf-agents.toml`, `[ci.measure.firn-build]` and `[ci.measure.firn-bytes]`).

    measure-firn.py --self-test
    measure-firn.py arguments MEASURE TEXT          checks a request's arguments, prints how many pairs it asks for
    measure-firn.py prepare-side                    firn-build, prepare phase, in one side's checkout
    measure-firn.py time-side                       firn-build, time phase, in one side's checkout
    measure-firn.py bytes --base DIR --candidate DIR --scratch DIR --arguments TEXT --out FILE

The programs measured are a table below: Firn's `firn-test` and Halo's end-to-end program, which live in their own
repositories and are fetched at the commits `.github/measure/programs.pin` names, and `apps-firn`, the candidate's own
`apps/firn`. Every side builds the same source, at one path, with the compiler of its own checkout.

`firn-build` is a measurement of `.github/measure.py`'s harness: it runs in each of the three checkouts, and writes
`piece,seconds` rows to the file `MEASURE_ROWS` names. The pieces are one total for each scenario the request names
(`scenarios=`), and for a build the seconds `--report` gives for its front end, split, clang compile and link. The
scenarios: a cold build, a cold check, a rebuild with no edit, and a rebuild after one edit of a constant (`edit-line`),
of the `doc` string of an interface record (`edit-doc-interface`), of the `doc` string of a function (`edit-doc-body`)
and of the body of a function called from many places (`edit-function-body`). A rebuild starts from a copy of the cache
the cold build left; the copy and the edit are made outside the timing.

`firn-bytes` is no timing: it runs once, builds each scenario with the base's compiler, the candidate's and the base's
again, in a process space of its own where the compiler's process id is the same every time, and writes
`program,compare,scenario,artifact,value`, `value` in bytes: how many bytes of the LLVM text and of the linked program
differ between two builds, the bytes a build writes, and the size of the cache after ten builds.

An argument the request gives and this file does not know is refused with the words it knows.
"""

import argparse
import contextlib
import csv
import io
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
import unittest
from unittest import mock
from pathlib import Path
from typing import NamedTuple

# The fixed order of the scenarios `firn-build` times.
SCENARIOS = (
    "cold-build",
    "cold-check",
    "none",
    "edit-line",
    "edit-doc-interface",
    "edit-doc-body",
    "edit-function-body",
)
# The scenarios a request that names none gets.
DEFAULT_SCENARIOS = SCENARIOS
# The edit each scenario that edits makes.
EDIT_OF = {
    "edit-line": "line",
    "edit-doc-interface": "doc-interface",
    "edit-doc-body": "doc-body",
    "edit-function-body": "function-body",
}
# What `--report` calls the seconds of a build's parts.
REPORT_PARTS = (
    ("front-end", "front_end_ms"),
    ("split", "split_ms"),
    ("compile", "compile_ms"),
    ("link", "link_ms"),
)
# The builds `firn-bytes` compares, and how many it makes in a row to see the cache grow.
BYTES_SCENARIOS = ("cold", "none", "line", "doc-interface", "doc-body", "function-body")
GROWTH_BUILDS = 10
# Pairs of timings come in threes: each side runs once in each place of the rotation (`.github/measure.py`).
PAIRS_STEP = 3
DEFAULT_PAIRS = 3
TAIL = 50
CHUNK = 1 << 20
HEX40 = re.compile(r"[0-9a-f]{40}")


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
    edits: dict
    # The file, text and the values (as the text's `{value}`) of the edit that makes the cache grow, one a build.
    growth: tuple
    # The downstream repository's pin name in `programs.pin`, or None for the candidate's own `apps/firn`.
    pin: object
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


_FIRN_APP = firn_edits("")
_FIRN_TEST = firn_edits("firn/")
_HALO = halo_edits()
PROGRAMS = {
    "apps-firn": Program("modules.wfg", "firn", (), _FIRN_APP[0], _FIRN_APP[1], None, ()),
    "firn-test": Program(
        "firn/modules.wfg", "firn", ("--par", "--par-call-grain", "off"), _FIRN_TEST[0], _FIRN_TEST[1], "firn-test", ("deps/halo-wf",)
    ),
    "halo-e2e": Program("tests/halo-e2e/modules.wfg", "test", (), _HALO[0], _HALO[1], "halo-e2e", ()),
}
DEFAULT_PROGRAM = "firn-test"


class Arguments(NamedTuple):
    program: str
    fragments: object
    scenarios: tuple
    pairs: int


def parse_arguments(text: str, measure: str) -> Arguments:
    """The words of a request to `firn-build` or `firn-bytes`, or the refusal that names the words each takes."""
    allowed = {
        "firn-build": ("program=", "fragments=", "scenarios=", "pairs="),
        "firn-bytes": ("program=", "fragments="),
    }
    if measure not in allowed:
        raise Failure(f"{measure} is no measurement of this file: it holds firn-build and firn-bytes")
    known = "; ".join(f"{word}..." for word in allowed[measure])
    program, fragments, scenarios, pairs = DEFAULT_PROGRAM, None, DEFAULT_SCENARIOS, DEFAULT_PAIRS
    seen = set()
    for word in text.split():
        key, equals, value = word.partition("=")
        if not equals or key + "=" not in allowed[measure]:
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
                if name not in SCENARIOS:
                    raise Failure(f"{measure}: scenarios={name} is no scenario: it takes {', '.join(SCENARIOS)}")
            if len(set(names)) != len(names):
                raise Failure(f"{measure}: scenarios= names a scenario twice")
            scenarios = tuple(name for name in SCENARIOS if name in names)
        else:
            if not (value.isascii() and value.isdigit()) or int(value) % PAIRS_STEP != 0 or int(value) == 0:
                raise Failure(
                    f"{measure}: pairs={value} is not a multiple of {PAIRS_STEP}: the three sides take turns in "
                    f"threes, so that each runs once in each place; fewer pairs would put one side always last"
                )
            pairs = int(value)
    return Arguments(program, fragments, scenarios, pairs)


def parse_pins(text: str) -> dict:
    """`name url commit` lines of `programs.pin`: the repository and the 40 hex digits of the commit of each program."""
    pins = {}
    for number, line in enumerate(text.splitlines(), 1):
        line = line.split("#", 1)[0].strip()
        if not line:
            continue
        parts = line.split()
        if len(parts) != 3:
            raise Failure(f"programs.pin, line {number}: {line!r} is not `name url commit`")
        name, url, commit = parts
        if name not in PROGRAMS or PROGRAMS[name].pin is None:
            raise Failure(f"programs.pin, line {number}: {name} is no downstream program")
        if not url.startswith("https://"):
            raise Failure(f"programs.pin, line {number}: {url} is not an https address")
        if not HEX40.fullmatch(commit):
            raise Failure(f"programs.pin, line {number}: {commit} is not 40 hex digits")
        if name in pins:
            raise Failure(f"programs.pin, line {number}: {name} is pinned twice")
        pins[name] = (url, commit)
    for name, program in PROGRAMS.items():
        if program.pin is not None and name not in pins:
            raise Failure(f"programs.pin pins no commit for {name}")
    return pins


def apply_edit(root: Path, edit: Edit, program: str) -> str:
    """Makes the edit in the source under `root` and returns the text of the file before it. The text must occur once."""
    path = root / edit.file
    if not path.is_file():
        raise Failure(f"{program}: the source has no file {edit.file}, which an edit of the measurement changes")
    before = path.read_text(encoding="utf-8")
    found = before.count(edit.old)
    if found != 1:
        raise Failure(
            f"{program}: the text an edit of the measurement changes occurs {found} times in {edit.file}, not once: "
            f"{edit.old[:60]!r}; the measurement's edits must follow the source (`.github/measure-firn.py`)"
        )
    path.write_text(before.replace(edit.old, edit.new), encoding="utf-8")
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


def parse_report(stdout: str) -> dict:
    """The `build` object of the `--report` line of a build."""
    for line in stdout.splitlines():
        if line.startswith('{"build"'):
            return json.loads(line)["build"]
    raise Failure("the compiler printed no build report: " + "\n".join(stdout.splitlines()[-5:]))


def run(argv: list, where: str, cwd=None) -> tuple:
    """Runs the compiler and returns its seconds and standard output; fails, with the end of its output, when it does
    not exit with 0. `where` says which side, program and scenario it was."""
    started = time.monotonic()
    done = subprocess.run(argv, cwd=cwd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    seconds = time.monotonic() - started
    out = done.stdout.decode("utf-8", "replace")
    if done.returncode != 0:
        tail = "\n".join((out + done.stderr.decode("utf-8", "replace")).splitlines()[-TAIL:])
        raise Failure(f"{where}: the compiler exited with {done.returncode}; the end of its output:\n{tail}")
    return seconds, out


def in_own_pid_space(argv: list) -> list:
    """The command, run where its process id is the same every time: the compiler writes it into the program."""
    return ["bwrap", "--dev-bind", "/", "/", "--unshare-pid", "--"] + argv


def copy_tree(source: Path, dest: Path) -> None:
    if dest.exists():
        shutil.rmtree(dest)
    shutil.copytree(source, dest, symlinks=True, ignore=shutil.ignore_patterns(".git"))


def fetch_program(name: str, dest: Path, candidate: Path, pins: dict) -> None:
    """The source of the program at `dest`: the candidate's `apps/firn`, or the pinned commit of a downstream."""
    program = PROGRAMS[name]
    if program.pin is None:
        copy_tree(candidate / "apps" / "firn", dest)
        return
    url, commit = pins[name]
    if dest.exists():
        shutil.rmtree(dest)
    dest.mkdir(parents=True)
    env = dict(os.environ, GIT_TERMINAL_PROMPT="0")

    def git(*args):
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


def build_compiler(checkout: Path, box: Path, out: Path) -> None:
    """Builds the compiler of `checkout` as the gate does, with the checkout seen at the one path `box`, so that the
    same commit built in two checkouts is the same bytes; and copies it to `out`."""
    box.mkdir(parents=True, exist_ok=True)
    # The timing workflows of the repository build the compiler without incremental compilation, whose code is slower.
    env = dict(os.environ, CARGO_INCREMENTAL="0")
    done = subprocess.run(
        ["cargo", "fetch", "--locked", "--manifest-path", str(checkout / "compiler" / "Cargo.toml")],
        stdin=subprocess.DEVNULL, capture_output=True, env=env,
    )
    if done.returncode != 0:
        raise Failure("cargo fetch failed:\n" + "\n".join(done.stderr.decode("utf-8", "replace").splitlines()[-TAIL:]))
    # The gate's build (`make -C compiler build`) without its time-budget wrapper, which takes the machine's one lock
    # for heavy commands.
    done = subprocess.run(
        ["bwrap", "--dev-bind", "/", "/", "--bind", str(checkout), str(box), "--chdir", str(box / "compiler"), "--",
         "cargo", "build", "--profile", "gate", "--bin", "whitefootc", "--locked", "--offline"],
        stdin=subprocess.DEVNULL, capture_output=True, env=env,
    )
    if done.returncode != 0:
        tail = "\n".join((done.stdout + done.stderr).decode("utf-8", "replace").splitlines()[-TAIL:])
        raise Failure(f"building the compiler of {checkout} failed with {done.returncode}:\n{tail}")
    out.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(checkout / "compiler" / "target" / "gate" / "whitefootc", out)


def compile_argv(compiler: Path, program: Program, src: Path, cache: Path, fragments, *, check=False, llvm=None, out=None, report=True) -> list:
    argv = [str(compiler)]
    if not check:
        argv += list(program.flags)
        if fragments and llvm is None:
            argv += ["--fragments", fragments]
    if check:
        argv += ["--check"]
    argv += ["--graph", str(src / program.graph), "--entry", program.entry, "--cache", str(cache)]
    if llvm is not None:
        argv += ["--emit-llvm", "-o", str(llvm)]
    elif not check:
        argv += ["-o", str(out)]
    if report and llvm is None:
        argv += ["--report"]
    return argv


# ----------------------------------------------------------------------------------------------------------------
# firn-build


def prepare_side(env: dict) -> None:
    scratch = Path(env["MEASURE_SCRATCH"])
    shared = scratch.parent
    side = env["MEASURE_SIDE"]
    args = parse_arguments(env.get("MEASURE_ARGUMENTS", ""), "firn-build")
    candidate = Path(env["MEASURE_CANDIDATE"])
    pins = parse_pins((candidate / ".github" / "measure" / "programs.pin").read_text(encoding="utf-8"))
    program_dir = shared / "program"
    if side == "base" or not program_dir.exists():
        fetch_program(args.program, program_dir, candidate, pins)
    build_compiler(Path.cwd(), shared / "box", scratch / "whitefootc")
    if side == "twin":
        same = (scratch / "whitefootc").read_bytes() == (shared / "base" / "whitefootc").read_bytes()
        print(f"the compiler of the twin is {'the same bytes as' if same else 'other bytes than'} the base's", flush=True)


def timed_build(compiler: Path, program: Program, src: Path, cache: Path, out: Path, fragments, where: str) -> tuple:
    seconds, stdout = run(compile_argv(compiler, program, src, cache, fragments, out=out), where)
    return seconds, parse_report(stdout)


def time_side(env: dict) -> list:
    """The rows of one timing of `firn-build` in one side: the (piece, seconds) pairs."""
    scratch = Path(env["MEASURE_SCRATCH"])
    shared = scratch.parent
    side = env["MEASURE_SIDE"]
    args = parse_arguments(env.get("MEASURE_ARGUMENTS", ""), "firn-build")
    program = PROGRAMS[args.program]
    compiler = scratch / "whitefootc"
    src = shared / "src"
    copy_tree(shared / "program", src)
    rows = []
    selected = set(args.scenarios)

    def add_build(scenario: str, seconds: float, report: dict) -> None:
        rows.append((scenario, seconds))
        for part, key in REPORT_PARTS:
            if key not in report:
                raise Failure(f"{side}, {args.program}, {scenario}: the build report has no {key}")
            rows.append((f"{scenario}-{part}", report[key] / 1000.0))

    out = scratch / "program-out"
    warm = scratch / "cache-warm"
    needs_warm = any(s == "none" or s in EDIT_OF for s in selected)
    if "cold-build" in selected or needs_warm:
        if warm.exists():
            shutil.rmtree(warm)
        seconds, report = timed_build(compiler, program, src, warm, out, args.fragments, f"{side}, {args.program}, cold-build")
        if "cold-build" in selected:
            add_build("cold-build", seconds, report)
    if "cold-check" in selected:
        cache = scratch / "cache-check"
        if cache.exists():
            shutil.rmtree(cache)
        seconds, _ = run(compile_argv(compiler, program, src, cache, None, check=True), f"{side}, {args.program}, cold-check")
        rows.append(("cold-check", seconds))
        shutil.rmtree(cache)
    for scenario in SCENARIOS[2:]:
        if scenario not in selected:
            continue
        cache = scratch / "cache-run"
        if cache.exists():
            shutil.rmtree(cache)
        shutil.copytree(warm, cache, symlinks=True)
        where = f"{side}, {args.program}, {scenario}"
        if scenario in EDIT_OF:
            with Edited(src, program.edits[EDIT_OF[scenario]], args.program):
                seconds, report = timed_build(compiler, program, src, cache, out, args.fragments, where)
        else:
            seconds, report = timed_build(compiler, program, src, cache, out, args.fragments, where)
        add_build(scenario, seconds, report)
        shutil.rmtree(cache)
    if needs_warm or "cold-build" in selected:
        shutil.rmtree(warm)
    if out.exists():
        out.unlink()
    return rows


# ----------------------------------------------------------------------------------------------------------------
# firn-bytes


def bytes_for_compiler(label: str, compiler: Path, args: Arguments, shared: Path, work: Path, namespace) -> dict:
    """What one compiler builds, for each of the `firn-bytes` scenarios, kept as files under `work/label`:
    {scenario: {'llvm': path, 'program': path, 'written': {...}}}. Every build of every compiler reads the source at
    the one path `shared/src`, which the program quotes in its positions."""
    program = PROGRAMS[args.program]
    src = shared / "src"
    copy_tree(shared / "program", src)
    mine = work / label
    mine.mkdir(parents=True)
    results = {}
    cold = mine / "cache-cold"
    llvm_cache = mine / "cache-llvm"

    def program_build(scenario: str, cache: Path, label_where: str) -> dict:
        out = mine / f"{scenario}.prog"
        before = tree_files(cache) if cache.exists() else {}
        _, stdout = run(namespace(compile_argv(compiler, program, src, cache, args.fragments, out=out)), label_where)
        report = parse_report(stdout)
        return {
            "fragment-text": report.get("fragment_text_bytes", 0),
            "cache-written": written_bytes(before, tree_files(cache)),
            "program": out.stat().st_size,
        }, out

    def llvm_build(scenario: str, cache: Path, label_where: str) -> Path:
        out = mine / f"{scenario}.ll"
        run(namespace(compile_argv(compiler, program, src, cache, None, llvm=out, report=False)), label_where)
        return out

    written, prog = program_build("cold", cold, f"{label}, {args.program}, cold")
    results["cold"] = {"program": prog, "written": written, "llvm": llvm_build("cold", llvm_cache, f"{label}, {args.program}, cold llvm")}
    for scenario in BYTES_SCENARIOS[1:]:
        entry = {}
        for kind in ("program", "llvm"):
            cache = mine / f"cache-{scenario}-{kind}"
            shutil.copytree(cold, cache, symlinks=True)
            where = f"{label}, {args.program}, {scenario} {kind}"
            edited = Edited(src, program.edits[scenario], args.program) if scenario != "none" else contextlib.nullcontext()
            with edited:
                if kind == "program":
                    entry["written"], entry["program"] = program_build(scenario, cache, where)
                else:
                    entry["llvm"] = llvm_build(scenario, cache, where)
            shutil.rmtree(cache)
        results[scenario] = entry
    return results


def growth_for_compiler(label: str, compiler: Path, args: Arguments, shared: Path, work: Path, namespace) -> list:
    """The size of the cache after each of a series of builds, each with another value in the one edited place."""
    program = PROGRAMS[args.program]
    src = shared / "src"
    copy_tree(shared / "program", src)
    cache = work / f"cache-growth-{label}"
    sizes = []
    for number in range(1, GROWTH_BUILDS + 1):
        with Edited(src, growth_edit(program, number), args.program):
            run(
                namespace(compile_argv(compiler, program, src, cache, args.fragments, out=work / f"growth-{label}.prog")),
                f"{label}, {args.program}, build {number} of the cache growth",
            )
        sizes.append(tree_bytes(cache))
    shutil.rmtree(cache)
    return sizes


def bytes_rows(args: Arguments, runs: dict, growth: dict) -> list:
    rows = []
    name = args.program

    def row(compare, scenario, artifact, value):
        rows.append([name, compare, scenario, artifact, value])

    for scenario in BYTES_SCENARIOS:
        for artifact in ("llvm", "program"):
            row("noise", scenario, artifact, differing_bytes(runs["base"][scenario][artifact], runs["base2"][scenario][artifact]))
            row("candidate-vs-base", scenario, artifact, differing_bytes(runs["candidate"][scenario][artifact], runs["base"][scenario][artifact]))
    for compiler in ("base", "candidate"):
        for scenario in BYTES_SCENARIOS[2:]:
            row(f"{compiler}-vs-none", scenario, "llvm", differing_bytes(runs[compiler][scenario]["llvm"], runs[compiler]["none"]["llvm"]))
        for scenario in BYTES_SCENARIOS:
            for artifact, value in runs[compiler][scenario]["written"].items():
                row(f"written-{compiler}", scenario, artifact, value)
        for number, size in enumerate(growth[compiler], 1):
            row(f"cache-{compiler}", f"after-{number}", "cache-bytes", size)
    return rows


def bytes_measure(args: Arguments, base_compiler: Path, candidate_compiler: Path, candidate: Path, scratch: Path, namespace) -> list:
    pins = parse_pins((candidate / ".github" / "measure" / "programs.pin").read_text(encoding="utf-8"))
    shared = scratch / "shared"
    fetch_program(args.program, shared / "program", candidate, pins)
    work = scratch / "work"
    if work.exists():
        shutil.rmtree(work)
    work.mkdir(parents=True)
    runs = {}
    for label, compiler in (("base", base_compiler), ("candidate", candidate_compiler), ("base2", base_compiler)):
        runs[label] = bytes_for_compiler(label, compiler, args, shared, work, namespace)
    growth = {
        label: growth_for_compiler(label, compiler, args, shared, work, namespace)
        for label, compiler in (("base", base_compiler), ("candidate", candidate_compiler))
    }
    return bytes_rows(args, runs, growth)


def write_bytes_csv(rows: list, out: Path) -> None:
    buffer = io.StringIO()
    writer = csv.writer(buffer, lineterminator="\n")
    writer.writerow(["program", "compare", "scenario", "artifact", "value"])
    writer.writerows(rows)
    out.write_text(buffer.getvalue(), encoding="utf-8")


# ----------------------------------------------------------------------------------------------------------------
# the command line


def command_line(argv=None) -> int:
    argv = sys.argv[1:] if argv is None else argv
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--self-test", action="store_true")
    sub = parser.add_subparsers(dest="command")
    p = sub.add_parser("arguments")
    p.add_argument("measure")
    p.add_argument("text", nargs="?", default="")
    sub.add_parser("prepare-side")
    sub.add_parser("time-side")
    p = sub.add_parser("bytes")
    for name in ("base", "candidate", "scratch", "arguments", "out"):
        p.add_argument(f"--{name}", required=True)
    options = parser.parse_args(argv)
    try:
        if options.self_test:
            return self_test()
        if options.command == "arguments":
            print(parse_arguments(options.text, options.measure).pairs)
        elif options.command == "prepare-side":
            prepare_side(dict(os.environ))
        elif options.command == "time-side":
            rows = time_side(dict(os.environ))
            with open(os.environ["MEASURE_ROWS"], "a", encoding="utf-8") as handle:
                for piece, seconds in rows:
                    handle.write(f"{piece},{seconds:.6f}\n")
        elif options.command == "bytes":
            args = parse_arguments(options.arguments, "firn-bytes")
            scratch = Path(options.scratch).resolve()
            compilers = {}
            for label, checkout in (("base", options.base), ("candidate", options.candidate)):
                compilers[label] = scratch / label / "whitefootc"
                build_compiler(Path(checkout).resolve(), scratch / "box", compilers[label])
            rows = bytes_measure(
                args, compilers["base"], compilers["candidate"], Path(options.candidate).resolve(), scratch, in_own_pid_space
            )
            write_bytes_csv(rows, Path(options.out))
        else:
            parser.print_usage(sys.stderr)
            return 2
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
mkdir -p "$cache"
[ -e "$cache/record-$sum" ] || echo "$sum" > "$cache/record-$sum"
if [ $emit = 1 ]; then echo "llvm $sum $graph" > "$out"; exit 0; fi
if [ $check = 1 ]; then [ $report = 1 ] && echo '{"verdict":"accepted"}'; exit 0; fi
echo "program $sum $graph" > "$out"
[ $report = 1 ] && echo '{"build":{"front_end_ms":10.0,"split_ms":1.5,"compile_ms":20.0,"link_ms":5.0,"fragment_text_bytes":7},"toolchain_facts":null}'
exit 0
"""


class SelfTest(unittest.TestCase):
    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.tmp = Path(self._tmp.name)
        self.addCleanup(self._tmp.cleanup)

    def candidate(self) -> Path:
        """A candidate checkout holding the repository's own `apps/firn` and a pin file."""
        root = self.tmp / "candidate"
        shutil.copytree(REPO / "apps" / "firn", root / "apps" / "firn")
        (root / ".github" / "measure").mkdir(parents=True)
        shutil.copy(REPO / ".github" / "measure" / "programs.pin", root / ".github" / "measure" / "programs.pin")
        return root

    def stand_in(self, where: Path) -> Path:
        where.parent.mkdir(parents=True, exist_ok=True)
        where.write_text(STAND_IN_COMPILER)
        where.chmod(0o755)
        return where

    # arguments
    def test_arguments_default_and_accepted(self):
        got = parse_arguments("", "firn-build")
        self.assertEqual((got.program, got.pairs, got.scenarios), ("firn-test", 3, SCENARIOS))
        got = parse_arguments("program=halo-e2e fragments=function scenarios=edit-line,none pairs=6", "firn-build")
        self.assertEqual((got.program, got.fragments, got.scenarios, got.pairs), ("halo-e2e", "function", ("none", "edit-line"), 6))
        self.assertEqual(parse_arguments("program=apps-firn", "firn-bytes").program, "apps-firn")

    def test_arguments_refused(self):
        for text in ("pairs=1", "pairs=2", "pairs=4", "pairs=5", "pairs=0", "pairs=x", "pairs=3 pairs=6", "scenarios=nothing",
                     "scenarios=none,none", "program=other", "fragments=all", "stray", "par"):
            with self.assertRaises(Failure, msg=text):
                parse_arguments(text, "firn-build")
        for text in ("pairs=3", "scenarios=none"):
            with self.assertRaises(Failure, msg=text):
                parse_arguments(text, "firn-bytes")
        with self.assertRaises(Failure):
            parse_arguments("", "rust-build")

    # the pins
    def test_pins(self):
        good = "# c\nfirn-test https://example.org/f " + "a" * 40 + "\nhalo-e2e https://example.org/h " + "b" * 40 + "\n"
        self.assertEqual(parse_pins(good)["halo-e2e"], ("https://example.org/h", "b" * 40))
        for bad in (good + "apps-firn https://x " + "c" * 40, good.replace("a" * 40, "a" * 39), good.replace("https", "http"),
                    good + "firn-test https://x " + "c" * 40, "firn-test https://x " + "c" * 40 + "\n", good + "word\n"):
            with self.assertRaises(Failure, msg=bad):
                parse_pins(bad)

    def test_the_pin_file_of_the_repository_is_well_formed(self):
        parse_pins((REPO / ".github" / "measure" / "programs.pin").read_text())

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

    def test_the_edits_of_apps_firn_match_once_and_change_the_file(self):
        program = PROGRAMS["apps-firn"]
        edits = list(program.edits.values()) + [growth_edit(program, n) for n in (1, GROWTH_BUILDS)]
        for edit in edits:
            root = self.tmp / "firn"
            copy_tree(REPO / "apps" / "firn", root)
            before = (root / edit.file).read_text()
            with Edited(root, edit, "apps-firn"):
                self.assertNotEqual((root / edit.file).read_text(), before, edit.file)
            self.assertEqual((root / edit.file).read_text(), before)

    def test_the_growth_edit_gives_other_text_each_build(self):
        for name, program in PROGRAMS.items():
            texts = {growth_edit(program, n).new for n in range(1, GROWTH_BUILDS + 1)}
            self.assertEqual(len(texts), GROWTH_BUILDS, name)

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
            fetch_program("halo-e2e", dest, self.tmp, {"halo-e2e": (str(origin), first)})
            self.assertEqual(sorted(path.name for path in dest.iterdir()), ["one"])
            with self.assertRaisesRegex(Failure, "halo-e2e: git fetch"):
                fetch_program("halo-e2e", dest, self.tmp, {"halo-e2e": (str(origin), "0" * 40)})

    # a whole firn-build timing, with the stand-in compiler
    def side_env(self, scratch: Path, candidate: Path, arguments: str = "program=apps-firn") -> dict:
        return {"MEASURE_SCRATCH": str(scratch), "MEASURE_SIDE": "base", "MEASURE_ARGUMENTS": arguments, "MEASURE_CANDIDATE": str(candidate)}

    def prepared(self, arguments: str = "program=apps-firn") -> dict:
        candidate = self.candidate()
        scratch = self.tmp / "scratch" / "firn-build" / "base"
        self.stand_in(scratch / "whitefootc")
        copy_tree(candidate / "apps" / "firn", scratch.parent / "program")
        return self.side_env(scratch, candidate, arguments)

    def test_time_side_writes_one_fixed_set_of_pieces(self):
        env = self.prepared()
        rows = time_side(env)
        pieces = [piece for piece, _ in rows]
        parts = [f"{s}-{p}" for s in SCENARIOS if s != "cold-check" for p in ("front-end", "split", "compile", "link")]
        self.assertEqual(sorted(pieces), sorted(list(SCENARIOS) + parts))
        self.assertEqual(len(set(pieces)), len(pieces))
        self.assertAlmostEqual(dict(rows)["edit-line-link"], 0.005)
        self.assertEqual(sorted(p for p, _ in time_side(env)), sorted(pieces))

    def test_time_side_takes_the_scenarios_it_is_asked_for(self):
        rows = time_side(self.prepared("program=apps-firn scenarios=cold-check,edit-doc-body"))
        self.assertEqual(sorted(p for p, _ in rows), sorted(["cold-check", "edit-doc-body"] + [f"edit-doc-body-{p}" for p in ("front-end", "split", "compile", "link")]))

    def test_time_side_leaves_the_source_as_it_found_it(self):
        env = self.prepared()
        time_side(env)
        shared = Path(env["MEASURE_SCRATCH"]).parent
        self.assertEqual(tree_bytes(shared / "src"), tree_bytes(shared / "program"))

    def test_time_side_says_which_build_the_compiler_refused(self):
        env = self.prepared("program=apps-firn scenarios=none")
        (Path(env["MEASURE_SCRATCH"]).parent / "program" / "bytes" / "bytes.wf").write_text("REJECTME")
        with self.assertRaisesRegex(Failure, r"(?s)base, apps-firn, cold-build: the compiler exited with 1.*REJECTME"):
            time_side(env)

    def test_time_side_refuses_a_source_the_edits_do_not_fit(self):
        env = self.prepared("program=apps-firn scenarios=edit-line")
        path = Path(env["MEASURE_SCRATCH"]).parent / "program" / "bytes" / "bytes.wf"
        path.write_text(path.read_text().replace("if length <= 24_u64 {", "if length <= 25_u64 {"))
        with self.assertRaisesRegex(Failure, "0 times in bytes/bytes.wf"):
            time_side(env)

    # a whole firn-bytes measurement, with the stand-in compiler
    def test_bytes_measure_rows(self):
        candidate = self.candidate()
        compiler = self.stand_in(self.tmp / "bin" / "whitefootc")
        args = parse_arguments("program=apps-firn", "firn-bytes")
        rows = bytes_measure(args, compiler, compiler, candidate, self.tmp / "scratch", lambda argv: argv)
        by = {(r[1], r[2], r[3]): r[4] for r in rows}
        self.assertTrue(all(r[0] == "apps-firn" for r in rows))
        self.assertTrue(all(isinstance(r[4], int) and r[4] >= 0 for r in rows))
        for scenario in BYTES_SCENARIOS:
            self.assertEqual(by[("noise", scenario, "llvm")], 0)
            self.assertEqual(by[("candidate-vs-base", scenario, "program")], 0)
        # The stand-in's bytes follow the source text: an edit changes them, and the compare says so.
        self.assertGreater(by[("base-vs-none", "line", "llvm")], 0)
        self.assertEqual(by[("written-base", "none", "fragment-text")], 7)
        self.assertGreater(by[("written-base", "cold", "cache-written")], 0)
        self.assertGreater(by[("written-base", "none", "program")], 0)
        sizes = [by[("cache-base", f"after-{n}", "cache-bytes")] for n in range(1, GROWTH_BUILDS + 1)]
        self.assertEqual(sizes, sorted(sizes))
        self.assertGreater(sizes[-1], sizes[0])
        out = self.tmp / "m.csv"
        write_bytes_csv(rows, out)
        self.assertEqual(out.read_text().splitlines()[0], "program,compare,scenario,artifact,value")
        self.assertNotIn(",s", "".join(out.read_text().splitlines()[0:1]).replace("scenario", ""))

    def test_bytes_measure_sees_two_compilers_that_write_other_bytes(self):
        candidate = self.candidate()
        base = self.stand_in(self.tmp / "base" / "whitefootc")
        other = self.tmp / "other" / "whitefootc"
        other.parent.mkdir()
        other.write_text(STAND_IN_COMPILER.replace('echo "program $sum $graph"', 'echo "program changed $sum $graph"'))
        other.chmod(0o755)
        args = parse_arguments("program=apps-firn", "firn-bytes")
        rows = bytes_measure(args, base, other, candidate, self.tmp / "scratch", lambda argv: argv)
        by = {(r[1], r[2], r[3]): r[4] for r in rows}
        self.assertEqual(by[("candidate-vs-base", "none", "llvm")], 0)
        self.assertGreater(by[("candidate-vs-base", "none", "program")], 0)
        self.assertEqual(by[("noise", "none", "program")], 0)


def self_test() -> int:
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(SelfTest)
    result = unittest.TextTestRunner(stream=sys.stderr, verbosity=1).run(suite)
    return 0 if result.wasSuccessful() else 1


if __name__ == "__main__":
    sys.exit(command_line())
