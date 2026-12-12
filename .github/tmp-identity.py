#!/usr/bin/env python3
"""Temporary, for #527's identity evidence (E1); removed with
`.github/workflows/tmp-debug-comparison.yml` before the full check.

Compiles the same programs with two compilers, the base's and the head's,
from the same directory with the same arguments, and compares what each
gives in `--emit-llvm` mode and as a linked image. The compiler writes its
process id into the image. Start it in a fresh PID namespace as the runner,
keeping the host settings unchanged. Each comparison requires both outputs.

  tmp-identity.py BASE HEAD WHAT SHARD/SHARDS

The six corpus shards passed in run 48964403165. Repeat the compute and
downstream shards on Ubuntu 24.04, which declares P_PIDFD for the runtime.
"""

import os
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path.cwd()
TEMP = pathlib.Path(os.environ.get("RUNNER_TEMP", "/tmp")) / "identity"


def items_downstream(what):
    if what == "kernels":
        compute = ROOT / "tests/programs/compute"
        return [
            (f"kernel {kernel}", compute, [f"{kernel}.wf"], mode)
            for kernel in ["mandelbrot", "records", "fir", "quadrature", "stencil"]
            for mode in ([], ["--par"])
        ]
    source = TEMP.parent / "src" / what
    if what == "firn-test":
        return [("firn-test", source, ["--graph", "firn/modules.wfg", "--entry", "firn"], mode)
                for mode in ([], ["--par"], ["--par", "--par-call-grain", "off"])]
    if what == "halo-e2e":
        return [("halo-e2e", source, ["--graph", "tests/halo-e2e/modules.wfg", "--entry", "test"], mode)
                for mode in ([], ["--par"])]
    if what == "snowghost":
        graph = (source / "renderer/modules.wfg").read_text()
        entries = re.findall(r"^\s*entry\s+([A-Za-z_][A-Za-z0-9_]*)\s*=", graph, re.M)
        return [(f"snowghost {entry}", source, ["--graph", "renderer/modules.wfg", "--entry", entry], mode)
                for entry in entries for mode in ([], ["--par"])]
    raise SystemExit(f"no programs named {what}")


def run(compiler, cwd, arguments, output, image):
    output.unlink(missing_ok=True)
    if image:
        command = [
            "sudo", "-n", "unshare", "--pid", "--fork", "--mount-proc",
            f"--setgid={os.getgid()}", f"--setuid={os.getuid()}", "--",
            compiler, *arguments, "-o", str(output),
        ]
    else:
        command = [compiler, "--emit-llvm", *arguments, "-o", str(output)]
    done = subprocess.run(command, cwd=cwd, capture_output=True, timeout=1800)
    made = output.read_bytes() if done.returncode == 0 and output.exists() else None
    return done.returncode, made, done.stdout + done.stderr


def first_difference(left, right):
    for number, (a, b) in enumerate(zip(left.splitlines(), right.splitlines()), 1):
        if a != b:
            return f"line {number}: {a[:160]!r} against {b[:160]!r}"
    return f"lengths {len(left)} and {len(right)}"


def compare(base, head, items):
    TEMP.mkdir(parents=True, exist_ok=True)
    same = 0
    differences = []
    for name, cwd, arguments, mode in items:
        label = f"{name} {' '.join(mode) or 'plain'}"
        for image in (False, True):
            what = "image" if image else "LLVM text"
            output = TEMP / ("program.out" if image else "program.ll")
            left = run(base, cwd, [*mode, *arguments], output, image)
            right = run(head, cwd, [*mode, *arguments], output, image)
            if left[1] is not None and left[1] == right[1]:
                same += 1
            elif left[1] is not None and right[1] is not None:
                where = first_difference(left[1], right[1]) if not image else (
                    f"{sum(a != b for a, b in zip(left[1], right[1]))} bytes differ, sizes {len(left[1])} and {len(right[1])}")
                differences.append(f"{label}: {what} differs: {where}")
            else:
                differences.append(
                    f"{label}: {what}: base exit {left[0]}, head exit {right[0]}: "
                    f"{(left[2] or right[2]).decode(errors='replace')[-300:]!r}")
    return same, differences


def report(title, same, differences):
    line = f"{title}: {same} identical, {len(differences)} different"
    print(line)
    summary = os.environ.get("GITHUB_STEP_SUMMARY")
    if summary:
        with open(summary, "a") as out:
            out.write(line + "\n\n" + "".join(f"- {text}\n" for text in differences))
    print(f"::notice title=identity::{line}")
    chunks, chunk = [], ""
    for text in differences:
        if len(chunk) + len(text) > 3800:
            chunks.append(chunk)
            chunk = ""
        chunk += text.replace("\n", " ") + " || "
    if chunk:
        chunks.append(chunk)
    for text in chunks[:9]:
        print("::error title=differs::" + text.replace("%", "%25").replace("\r", ""))
    for text in differences:
        print(text)
    return 1 if differences else 0


def main():
    base, head, what, part = sys.argv[1:]
    items = items_downstream(what)
    title = f"{what} {part}"
    count = {"kernels": 10, "firn-test": 3, "halo-e2e": 2, "snowghost": 52}[what]
    if len(items) != count:
        raise SystemExit(f"{title} expected {count} inputs, found {len(items)}")
    shard, shards = map(int, part.split("/"))
    items = [item for index, item in enumerate(items) if index % shards == shard - 1]
    sys.exit(report(title, *compare(base, head, items)))


if __name__ == "__main__":
    main()
