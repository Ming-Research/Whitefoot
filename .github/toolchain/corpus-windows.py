#!/usr/bin/env python3
"""Read the Windows I/O corpus selection and check packaged corpus results."""

import re
import sys
from pathlib import Path


STAGE_CALL = re.compile(
    r'''[ \t]*stage_script[ \t]+'''
    r'''(?:windows-corpus|'windows-corpus'|"windows-corpus")(?=[ \t<]|$)'''
)
RUN_HEADER = re.compile(r"( *)run:[ \t]+\|[ \t]*")
FILTER = re.compile(r"(?:[a-zA-Z_][a-zA-Z_0-9]*::)+")
IO_WORKFLOW = Path(__file__).resolve().parents[1] / "workflows" / "io-hosts-windows.yml"


def run_lines_after(lines, index):
    """Yield the remaining shell lines of the enclosing literal YAML run block."""
    for start in range(index - 1, -1, -1):
        header = RUN_HEADER.fullmatch(lines[start])
        if header:
            break
    else:
        raise ValueError("expected the windows-corpus stage in a literal YAML run block")

    preceding = lines[start + 1:index + 1]
    first = next(line for line in preceding if line.strip())
    indent = first[:len(first) - len(first.lstrip(" "))]
    if len(indent) <= len(header[1]) or any(
        line.strip() and not line.startswith(indent) for line in preceding
    ):
        raise ValueError("expected the windows-corpus stage in a literal YAML run block")

    for line in lines[index + 1:]:
        if line.strip() and not line.startswith(indent):
            return
        yield line.removeprefix(indent)


def windows_filters(workflow):
    lines = workflow.splitlines()
    calls = [(index, call) for index, line in enumerate(lines) if (call := STAGE_CALL.match(line))]
    if len(calls) != 1:
        raise ValueError("expected one windows-corpus stage in the I/O workflow")
    index, call = calls[0]
    if not re.fullmatch(r"[ \t]*<<[ \t]*'STAGE'[ \t]*", lines[index][call.end():]):
        raise ValueError("expected the windows-corpus stage to open a quoted STAGE here-document")
    body = []
    for line in run_lines_after(lines, index):
        if line == "STAGE":
            break
        body.append(line)
    else:
        raise ValueError("the windows-corpus stage has no closing STAGE line")

    # The stage contains one literal command. Join Bash line continuations
    # without evaluating the shell source or combining separate commands.
    command = "\n".join(body).replace("\\\n", "").strip()
    words = command.split()
    if "\n" in command or words[:2] != ["cargo", "test"] or words.count("--") != 1:
        raise ValueError("expected one cargo test command in the windows-corpus stage")
    separator = words.index("--")
    if (words[separator - 2:separator] != ["--test", "corpus"]
            or any(not re.fullmatch(r"[a-zA-Z_0-9./=-]+", word) for word in words[2:separator - 2])):
        raise ValueError("expected a literal cargo test --test corpus -- command")

    filters = words[separator + 1:]
    if not filters or any(not FILTER.fullmatch(word) for word in filters):
        raise ValueError("expected literal test module prefixes after -- in the windows-corpus stage")
    return filters


def check_coverage(filters, listing, log):
    expected = {line.removesuffix(": test") for line in listing.splitlines() if line.endswith(": test")}
    if not expected:
        raise ValueError("the candidate lists no selected Windows corpus tests")
    # The listing comes from the selectors the runner passed; hold it against
    # the workflow's own, so that a damaged or stale selector cannot hide.
    unmatched = [prefix for prefix in filters if not any(prefix in name for name in expected)]
    if unmatched:
        raise ValueError("the listing has no test for:\n  " + "\n  ".join(unmatched))
    passed = set(re.findall(r"^test (\S+) \.\.\. ok$", "\n".join(log.splitlines()), re.MULTILINE))
    missing = sorted(expected - passed)
    if missing:
        raise ValueError("Windows corpus tests did not pass:\n  " + "\n  ".join(missing))


def self_test(workflow):
    import subprocess
    import tempfile
    from textwrap import indent

    filters = windows_filters(workflow)
    for required in ("programs::process_exit::", "programs::open_read_paths::"):
        assert required in filters, f"the I/O workflow did not select {required}"

    marker = "stage_script windows-corpus <<'STAGE'"
    command = "cargo test --test corpus -- programs::one:: programs::two::"
    stage = f"{marker}\n{command}\nSTAGE\n"
    spaced_stage = stage.replace(marker, "stage_script\t\"windows-corpus\"<< 'STAGE'")
    shifted_call = f"set -euo pipefail\n  {marker}\n{command}\nSTAGE\n"
    for source in (stage, spaced_stage, shifted_call):
        assert windows_filters("run: |\n" + indent(source, "  ")) == ["programs::one::", "programs::two::"]
    second_stage = stage.replace(marker, "stage_script  windows-corpus <<'STAGE'").replace(
        "programs::two::", "programs::three::"
    )

    invalid = (
        (command, "expected one windows-corpus stage"),
        (stage + stage, "expected one windows-corpus stage"),
        (stage + second_stage, "expected one windows-corpus stage"),
        (stage + spaced_stage, "expected one windows-corpus stage"),
        (stage.replace("<<'STAGE'", "<<STAGE"), "to open a quoted STAGE here-document"),
        (f"{marker}\n{command}\n", "has no closing STAGE line"),
        (stage.replace("\nSTAGE\n", "\nSTAGE \n"), "has no closing STAGE line"),
        (shifted_call.replace("\nSTAGE\n", "\n  STAGE\n"), "has no closing STAGE line"),
        (f"{marker}\n{command}\n{command}\nSTAGE\n", "expected one cargo test command"),
        (stage.replace("--test corpus", "--lib"), "expected a literal cargo test --test corpus"),
        (stage.replace(" programs::one:: programs::two::", ""), "expected literal test module prefixes"),
        (stage.replace("programs::two::", "$FILTER"), "expected literal test module prefixes"),
    )
    for source, error in invalid:
        try:
            windows_filters("run: |\n" + indent(source, "  "))
        except ValueError as failure:
            assert error in str(failure), str(failure)
        else:
            raise AssertionError(f"invalid selection passed: {source!r}")

    with tempfile.TemporaryDirectory() as work:
        listing = Path(work) / "list.txt"
        log = Path(work) / "corpus.log"
        names = [f"{prefix}runs" for prefix in filters]

        def write(path, lines):
            path.write_bytes("".join(f"{line}\r\n" for line in lines).encode())

        write(listing, [f"{name}: test" for name in names])
        write(log, [f"test {name} ... ok" for name in names])
        check = [sys.executable, "-I", __file__, "check", listing, log]
        subprocess.run(check, check=True)

        write(log, [f"test {name} ... ok" for name in names[:-1]])
        missing = subprocess.run(check, capture_output=True, text=True)
        assert missing.returncode == 1 and names[-1] in missing.stderr, missing

        # A runner that passed Cargo damaged selectors lists and runs only the
        # groups of the intact ones, so the listing and the log still agree.
        write(listing, [f"{names[-1]}: test"])
        write(log, [f"test {names[-1]} ... ok"])
        narrowed = subprocess.run(check, capture_output=True, text=True)
        assert narrowed.returncode == 1 and filters[0] in narrowed.stderr, narrowed

        write(listing, ["0 tests, 0 benchmarks"])
        empty = subprocess.run(check, capture_output=True, text=True)
        assert empty.returncode == 1 and "no selected Windows corpus tests" in empty.stderr, empty
    print("windows-corpus: selection and coverage checks passed")


def main(arguments):
    match arguments:
        case ["filters"]:
            # Bash reads these lines; Windows Python would end them with CRLF.
            sys.stdout.reconfigure(newline="\n")
            print(*windows_filters(IO_WORKFLOW.read_text(encoding="utf-8")), sep="\n")
        case ["check", listing, log]:
            filters = windows_filters(IO_WORKFLOW.read_text(encoding="utf-8"))
            check_coverage(filters, Path(listing).read_text(encoding="utf-8"), Path(log).read_text(encoding="utf-8"))
        case ["--self-test"]:
            self_test(IO_WORKFLOW.read_text(encoding="utf-8"))
        case _:
            raise ValueError("usage: corpus-windows.py filters | check LISTING LOG | --self-test")


if __name__ == "__main__":
    try:
        main(sys.argv[1:])
    except (OSError, ValueError) as error:
        sys.exit(f"windows-corpus: {error}")
