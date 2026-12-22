#!/usr/bin/env python3
"""One timed run of the measure workflow's scripts (`measure/interpreter-compare`,
`measure/compiler-compare`, `measure/hash-map-bench`): the launch and the checks of
`interp.py` and of the hash-map comparison's `compare.py`, used as they are, and
the metrics one run writes for `ci/measure.py`.

    measure_run.py interp RUN WORKLOAD CORE ROWS [--with-cpu]
    measure_run.py hash-map IMAGE PIECE CORE ROWS
    measure_run.py hash-map-pieces SIZES
    measure_run.py drain IMAGE PIECE CORE ROWS
    measure_run.py drain-pieces

`interp` makes one pinned launch of the workload (`coremark` or `fib`) by the image
`RUN/images/<kind>-candidate` that `interp.py build` lays out, checks the output
against the workload's own definition, and writes `wall` (the wall seconds of the
launch) to ROWS, `metric,value` a line, and with `--with-cpu` also `cpu`, the user
and sys CPU seconds the kernel accounted to it. `hash-map` makes one pinned launch
of the hash-map benchmark image for the piece `OPERATION-SIZE` (as
`hash-map-pieces` names them), checks every row against what the workload's
definition gives, and writes `wall`, the median of its measured samples in seconds
per operation. `hash-map-pieces` prints the pieces of a list of sizes, one a line.
`drain` makes one pinned launch of the removal-tail image (`tail.wf`) for the piece
`drain-p99-SIZE` or `drain-max-SIZE` (as `drain-pieces` names them, at the tail
sizes of `compare.py`), checks that it removed every pair and that its rows have
their form, and writes `wall`, the 99th percentile or the maximum of one removal's
seconds while the map drains from full to empty. The harness runs the scripts in each checkout and keeps the rounds and the
judgment; nothing here repeats a run or decides anything.
"""
import os
import statistics
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, "..", "hash-map-compare"))
import compare  # noqa: E402
import interp  # noqa: E402

SIZES = "1000,10000,1000000"
SAMPLES = 5
# The statistics of one drain a removal-tail piece reports.
DRAIN_STATISTICS = ("p99", "max")


def pieces(sizes):
    """The pieces of the hash-map cells: each operation at each size, as `OPERATION-SIZE`."""
    names = []
    for size_text in sizes.split(","):
        if not size_text.isdigit() or int(size_text) < 1:
            raise compare.Invalid(f"size {size_text!r} is not a positive integer")
    for operation in sorted(compare.OPERATIONS):
        for size_text in sizes.split(","):
            names.append(f"{compare.OPERATIONS[operation]}-{int(size_text)}")
    return names


def split_piece(piece):
    """The operation number and the size of a piece."""
    name, _, size = piece.rpartition("-")
    by_name = {text: number for number, text in compare.OPERATIONS.items()}
    if name not in by_name or not size.isdigit():
        raise compare.Invalid(f"{piece!r} is no piece of the hash-map cells")
    return by_name[name], int(size)


def hash_map_wall(image, piece, core):
    """The median seconds per operation of one process's measured samples, after checking every row."""
    operation, size = split_piece(piece)
    lines = compare.launch(image, [operation, size, SAMPLES, 0], core)
    expected_ops, expected_check = compare.expected_row(operation, size)
    samples = {}
    for fields in lines:
        if len(fields) != 7 or int(fields[0]) != operation or int(fields[1]) != size:
            raise compare.Invalid(f"{piece}: row {fields}")
        sample, ops, ns, check, extra = (int(value) for value in fields[2:])
        if ops != expected_ops or check != expected_check or extra != 0:
            raise compare.Invalid(f"{piece} sample {sample}: ops {ops} check {check} extra {extra}, "
                                  f"expected {expected_ops} {expected_check} 0")
        if ns <= 0:
            raise compare.Invalid(f"{piece} sample {sample}: no time")
        samples[sample] = ns / ops
    if sorted(samples) != list(range(SAMPLES + 1)):
        raise compare.Invalid(f"{piece}: samples {sorted(samples)}")
    return statistics.median(samples[s] for s in range(1, SAMPLES + 1)) / 1e9


def drain_pieces():
    """The pieces of the removal tail: each statistic at each of `compare.py`'s tail sizes, as `drain-STAT-SIZE`."""
    return [f"drain-{statistic}-{size}" for statistic in DRAIN_STATISTICS for size in compare.TAIL_SIZES]


def drain_wall(image, piece, core):
    """The 99th percentile or the maximum seconds of one removal of one drain, after checking its rows."""
    if piece not in drain_pieces():
        raise compare.Invalid(f"{piece!r} is no piece of the removal tail")
    _, statistic, size_text = piece.split("-")
    size = int(size_text)
    lines = compare.launch(image, [size], core)
    if not lines or len(lines[0]) != 6 or any(len(fields) != 4 for fields in lines[1:]):
        raise compare.Invalid(f"{piece}: output {lines}")
    drained, found, _p50, p99, _p999, maximum = (int(value) for value in lines[0])
    if drained != size or found != size:
        raise compare.Invalid(f"{piece}: drained {drained} pairs and found {found}, expected {size} and {size}")
    for before, after, left, ns in ((int(value) for value in fields) for fields in lines[1:]):
        if after >= before or left >= size or ns <= 0:
            raise compare.Invalid(f"{piece}: capacity change {before} -> {after} at {left} pairs left, {ns} ns")
    if statistic == "p99":
        if p99 >= compare.TAIL_EXACT:
            raise compare.Invalid(f"{piece}: the 99th percentile is {compare.TAIL_EXACT} ns or more, "
                                  "which the program does not resolve")
        value = p99
    else:
        value = maximum
    if value <= 0:
        raise compare.Invalid(f"{piece}: no time")
    return value / 1e9


def main(argv):
    try:
        if len(argv) == 2 and argv[0] == "hash-map-pieces":
            print("\n".join(pieces(argv[1])))
            return 0
        if argv == ["drain-pieces"]:
            print("\n".join(drain_pieces()))
            return 0
        if len(argv) >= 5 and argv[0] == "interp":
            run, workload, core, rows = argv[1], argv[2], int(argv[3]), argv[4]
            interp.select_workloads(workload)
            launch = interp.launch(run, workload, "candidate", core)
            text = f"wall,{launch.wall_ns / 1e9!r}\n"
            if "--with-cpu" in argv[5:]:
                text += f"cpu,{(launch.usage['user_ns'] + launch.usage['sys_ns']) / 1e9!r}\n"
        elif len(argv) == 5 and argv[0] == "hash-map":
            image, piece, core, rows = argv[1], argv[2], int(argv[3]), argv[4]
            text = f"wall,{hash_map_wall(image, piece, core)!r}\n"
        elif len(argv) == 5 and argv[0] == "drain":
            image, piece, core, rows = argv[1], argv[2], int(argv[3]), argv[4]
            text = f"wall,{drain_wall(image, piece, core)!r}\n"
        else:
            print(__doc__, file=sys.stderr)
            return 2
    except (compare.Invalid, OSError) as error:
        print(f"measure_run.py: {error}", file=sys.stderr)
        return 1
    with open(rows, "w") as out:
        out.write(text)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
