"""Independent comparisons for the expansion experiment's normalized result rows.

Compiler output and graph traversal use different local indices. Callers pass
resolved, comparable keys here, including the phase and site on each edge.
The timing harness has no way to check sets of requests or refusal witnesses.
"""

import csv
import io
import json
import os
import re
import shutil
import subprocess
import sys
import tarfile
import time
from copy import deepcopy
from hashlib import sha256
from math import isfinite
from pathlib import Path
from tempfile import TemporaryDirectory


SIDES = ("base", "twin", "candidate")
PIECE = "expansion-pilot"
PROBE = "expansion-probe"
HERE = Path(__file__).resolve().parent
MODEL_TESTS = {
    "two_closed_sites_and_one_implicit_target",
    "each_recursive_position_resets_independently",
    "duplicate_calls_preserve_sites_without_expanding_twice",
    "first_excess_needs_no_suffix",
    "a_shared_key_keeps_both_origins_and_the_bound_vector",
    "only_the_last_assignment_overflows",
    "an_unrelated_declaration_moves_only_the_pooled_verdict",
    "families_report_their_least_limits",
}


class Mismatch(ValueError):
    pass


def expect(label, actual, expected):
    if actual != expected:
        raise Mismatch(f"{label}: got {actual!r}, expected {expected!r}")


def same_members(label, actual, expected):
    for direction, difference in (("missing", expected - actual), ("extra", actual - expected)):
        if difference:
            raise Mismatch(f"{label}: {direction} {min(difference, key=repr)!r}")


def reconcile(observed, modeled):
    # Multiplicities belong in the work counters. Two calls at distinct sites
    # are distinct edges even if both reach the very same instance.
    same_members("request", set(observed), set(modeled))


def check_limits(row, eligible, arrivals, union, minimum_b, minimum_c):
    same_members("eligible", set(row["eligible"]), set(eligible))
    same_members("origins", set(row["arrivals"]), set(arrivals))
    for site, vectors in arrivals.items():
        same_members(f"vectors at {site}", set(row["arrivals"][site]), set(vectors))
    same_members("union", set(row["union"]), set(union))
    expect("B", row["B"], minimum_b)
    expect("C", row["C"], minimum_c)


def check_walk(row, limit, expected):
    # An early refusal need only show enough distinct arrivals at the target.
    # Do not demand an exhaustive trace of the suffix it avoided.
    if expected is None:
        expect("walk", row["outcome"], "complete")
        expect("pending", row["pending"], 0)
        return
    expect("walk", row["outcome"], "excess")
    witness = row["witness"]
    expect("witness length", len(witness), limit + 1)
    expect("distinct witness", len(set(witness)), limit + 1)
    same_members("witness", set(witness), set(expected))


def check_reading(row, fields):
    for field in fields:
        if field not in row:
            raise Mismatch(f"absent {field}")
        value = row[field]
        if type(value) not in (float, int) or not isfinite(value) or value < 0:
            raise Mismatch(f"bad {field}: {value!r}")


def check_callback(row, called):
    expect("component", row["component"], True)
    expect("caller", row["caller"], "accept")
    expect("execution", row["execution"], called)
    expect("entry", row["entry"], "STOR-8" if called else "accept")


def check_pair(row, separate):
    # Written independently of the implementation's K calculation.
    if separate:
        check_limits(row, ("s", "t"), {"s": ("x", "y"), "t": ("z",)},
                     ("x", "y", "z"), 2, 2)
    else:
        check_limits(row, ("s", "t"), {"s": ("x", "y"), "t": ("x",)},
                     ("x", "y"), 2, 1)
    for name in ("A", "B1"):
        check_walk(row[name], 1, ("x", "y"))
    check_walk(row["C1"], 2, ("x", "y", "z") if separate else None)
    check_walk(row["B2"], 2, None)
    check_walk(row["C2"], 4, None)


def control():
    complete = {"outcome": "complete", "pending": 0}
    excess = {"outcome": "excess", "witness": ["x", "y"]}
    # Each call to the same target keeps its own written position.
    requests = [("concrete", "f<u8>", site, "call", "g", "Left<u8>")
                for site in ("first", "second")]
    return {
        "requests": requests,
        "pair": {"eligible": ["s", "t"], "arrivals": {"s": ["x", "y"], "t": ["x"]},
                 "union": ["x", "y"], "B": 2, "C": 1,
                 "A": deepcopy(excess), "B1": deepcopy(excess),
                 "C1": deepcopy(complete), "B2": deepcopy(complete), "C2": deepcopy(complete)},
        "callback": {"component": True, "caller": "accept", "execution": False, "entry": "accept"},
        "steps": 2, "shared_terms": 1, "terminal": "CONST-1", "proof_roots": 0,
    }


def check_control(row):
    reconcile(row["requests"], control()["requests"])
    check_pair(row["pair"], False)
    check_callback(row["callback"], False)
    expect("step keys", row["steps"], 2)
    expect("shared child", row["shared_terms"], 1)
    expect("terminal", row["terminal"], "CONST-1")
    check_reading(row, ["proof_roots"])


def slice_identity(run, base, candidate, first, rounds, piece=PIECE):
    if piece not in (PIECE, PROBE):
        raise Mismatch(f"unknown piece {piece}")
    return {
        "run": str(run), "base": base, "candidate": candidate,
        "first": int(first), "rounds": int(rounds),
        "piece": piece, "sha256": sha256((HERE / "pilot.wf").read_bytes()).hexdigest(),
    }


def current_slice():
    piece = "MEASURE_PIECE" if os.environ["MEASURE_PHASE"] == "time" else "MEASURE_PIECES"
    return slice_identity(*(os.environ[name] for name in
                            ("GITHUB_RUN_ID", "BASE", "COMMIT", "FIRST", "ROUNDS", piece)))


def check_csv(data, identity):
    start = identity["first"]
    expected = {(side, str(i), identity["piece"]) for side in SIDES
                for i in range(start, start + identity["rounds"])}
    walls = {}
    reader = csv.DictReader(io.StringIO(data))
    expect("CSV columns", reader.fieldnames, ["side", "round", "piece", "took", "wall"])
    for row in reader:
        key = row["side"], row["round"], row["piece"]
        if key in walls:
            raise Mismatch(f"duplicate timing {key}")
        values = {k: float(row[k]) for k in ("took", "wall")}
        check_reading(values, ("took", "wall"))
        walls[key] = values["wall"]
    same_members("timings", set(walls), expected)
    return walls


def read_records(files, identity, timing_csv=None):
    walls = check_csv(timing_csv, identity) if timing_csv is not None else {}
    checks = set()
    # Preparation happens once per side, before the timed rounds start.
    records = {}
    for side in SIDES:
        name = f"expansion-{side}.jsonl"
        if name not in files:
            raise Mismatch(f"missing file {name}")
        for line in files[name].splitlines():
            try:
                row = json.loads(line)
            except json.JSONDecodeError as error:
                raise Mismatch(f"invalid JSON in {name}") from error
            for field, value in identity.items():
                expect(field, row.get(field), value)
            expect("side", row.get("side"), side)
            expect("compiler", row.get("compiler"), identity["candidate" if side == "candidate" else "base"])
            if row["kind"] == "check":
                expect("phase", row.get("phase"), "time")
                number = row.get("round")
                key = side, str(number), row["piece"]
                if type(number) is not int or key not in walls:
                    raise Mismatch(f"check round {key} has no timing")
                if key in checks:
                    raise Mismatch(f"duplicate check {key}")
                checks.add(key)
                expect("check exit", row.get("exit"), 0)
                check_reading(row, ["wall"])
                expect(f"check wall {key}", row["wall"], walls[key])
                continue
            expect("phase", row.get("phase"), "prepare")
            if "round" in row:
                raise Mismatch("preparation record has a round")
            key = side, row["kind"]
            if key in records:
                raise Mismatch(f"duplicate record {key}")
            records[key] = row
    expected = {(side, kind) for side in SIDES for kind in ("self-test", "pilot")}
    same_members("records", set(records), expected)
    same_members("checks", checks, set(walls))
    return records


def check_pilot(records, strict):
    reference = records["base", "pilot"]
    for side in SIDES:
        report = records[side, "self-test"]
        expect("self-test", report.get("test"), "pass")
        expect("detected", report.get("detected"), list(negative_controls()))
        expect("delivery controls", report.get("delivery"), list(delivery_controls()))
        if report["piece"] == PROBE:
            expect("probe controls", report.get("probe_controls"), list(probe_controls()))
        if side == "base":
            expect("model tests", report.get("model"), sorted(MODEL_TESTS))
            check_refusals(report.get("refusals", {}))
            check_families(report)
        row = records[side, "pilot"]
        expect("input", row.get("input"), "pilot.wf")
        expect("source bytes", row.get("bytes"), (HERE / "pilot.wf").stat().st_size)
        expect("verdict", row.get("verdict"), "exit 0\n")
        expect("emission", row.get("emit_exit"), 0)
        expect("definitions", row.get("definitions"), {"fork": 1, "leaf": 1})
        expect("profile", row.get("profile"), "gate")
        expect("cache", row.get("cache"), False)
        if type(row.get("llvm_bytes")) is not int or row["llvm_bytes"] <= 0:
            raise Mismatch("missing LLVM text")
        digest = row.get("llvm_sha256", "")
        if len(digest) != 64 or any(c not in "0123456789abcdef" for c in digest):
            raise Mismatch("invalid LLVM digest")
        for field in ("llvm_bytes", "llvm_sha256", "core", "rustc"):
            if not row.get(field):
                raise Mismatch(f"absent {field}")
            expect(field, row[field], reference[field])
        if side == "candidate" and row["piece"] == PROBE and strict:
            expect("probe oracle", row["probe"]["oracle"], "pass")
            check_probe(row["probe"], row["llvm_sha256"])


def check_pilot_graph(phase, reading):
    # This oracle is specific to pilot.wf. Resolve the trace's local IDs
    # against actual source offsets and exact argument shapes, independently
    # of the compiler's traversal and the order in which it saw the calls.
    if reading["mismatches"]:
        raise Mismatch(f"mismatch rows: {reading['mismatches'][0]}")
    if reading["errors"]:
        raise Mismatch(f"model error: {reading['errors'][0]}")
    symbolic = phase == "symbolic"
    source = (HERE / "pilot.wf").read_bytes()
    first = source.index(b"leaf::<")
    offsets = [first, source.index(b"leaf::<", first + 1), source.index(b"fork::<")]
    # The unit also holds the prelude's and the library's sites. The rest of
    # the unit is judged by its mismatch rows.
    sites = sorted((row for row in reading["sites"] if row[3] == "pilot.wf"), key=lambda row: row[4])
    expect("written position", [(file, start) for *_, file, start in sites],
           [("pilot.wf", offset) for offset in offsets])
    expect("site kind", [kind for _, kind, *_ in sites], ["call"] * 3)
    # FN-6's lexical test: only the call in main is closed as written.
    expect("closed site", [closed for _, _, closed, *_ in sites], [0, 0, 1])
    # Each written request has one site row; a bound call and a binding are
    # counted apart.
    expect("written calls", reading["written_calls"],
           sum(row[1] not in ("bound", "binding") for row in reading["sites"]))
    left, right, root = [site for site, *_ in sites]
    expect("distinct sites", len({left, right, root}), 3)
    if not all(type(site) is int and 0 <= site < reading["syntax_nodes"] for site in (left, right, root)):
        raise Mismatch("site outside syntax")

    # The key table also lists every seed of the unit, the prelude's and the
    # library interfaces' included. Judge the keys the pilot's rows name.
    written = {row[0] for row in sites}
    pilot_edges = [edge for edge in reading["edges"] if edge[1] in written]
    referenced = {edge[4] for edge in pilot_edges} | {edge[5] for edge in pilot_edges}
    pilot_origins = [origin for origin in reading["origins"] if origin[2] in {edge[5] for edge in pilot_edges}]
    # Main is an ordinary seed in every phase, named by no edge if its call is lost.
    referenced |= {key[0] for key in reading["keys"] if key[2] == "main" and not key[3]}
    keys = [key for key in reading["keys"] if key[0] in referenced]
    table = {index: values for index, *values in reading["nodes"]}
    expect("node IDs", len(table), len(reading["nodes"]))
    reached, pending = set(), [arg for *_, args in keys for arg in args]
    while pending:
        index = pending.pop()
        if index not in reached:
            reached.add(index)
            pending.extend(term_children(*table[index]))
    declarations = {}
    for _, decl, name, _ in keys:
        expect("declaration identity", declarations.setdefault(name, decl), decl)
    same_members("declarations", set(declarations), {"main", "fork", "leaf"})
    expect("declaration count", len(set(declarations.values())), 3)
    fork = declarations["fork"]
    nodes = {index: tuple(table[index]) for index in reached}
    if not all(type(i) is int and 0 <= i < reading["terms"] for i in nodes):
        raise Mismatch("term outside table")
    by_value = {value: index for index, value in nodes.items()}
    expect("argument identity", len(by_value), 4 if symbolic else 2)
    expect("shared terms", len(nodes), len(by_value))
    expected = {("main", ())}
    try:
        concrete = by_value["U8",]
        for term in ([concrete, by_value["param", fork, 0]] if symbolic else [concrete]):
            expected.add(("fork", (term,)))
            expected.add(("leaf", (by_value["Box", term],)))
    except KeyError as error:
        raise Mismatch(f"argument identity: missing {error}") from error
    instances = {(name, tuple(args)): i for i, _, name, args in keys}
    same_members("instance key", set(instances), expected)
    expect("shared keys", len(keys), len(instances))
    expect("key IDs", len(set(instances.values())), len(instances))
    edges = [(root, "main", "fork", instances["main", ()], instances["fork", (concrete,)])]
    origins = []
    for name, args in expected:
        if name == "fork":
            caller = instances[name, args]
            target = instances["leaf", (by_value["Box", args[0]],)]
            edges.extend((site, "fork", "leaf", caller, target) for site in (left, right))
            origin = ("site", root) if args == (concrete,) else ("symbolic", fork)
            origins.append((*origin, target))
    expect("edge kind", sorted({kind for kind, *_ in pilot_edges}), ["call"])
    actual = [tuple(edge[1:]) for edge in pilot_edges]
    expect("duplicate edge", len(set(actual)), len(actual))
    reconcile(actual, edges)
    # The call relation's rows are the kinds an observed call takes. A request
    # count may exceed it: the compiler may request one instance more than once.
    expect("edge coverage", reading["distinct_edges"],
           sum(edge[0] in ("call", "bound", "operand", "unwritten") for edge in reading["edges"]))
    expect("implicit origins", sorted(map(tuple, pilot_origins)), sorted(origins))
    return sites, declarations, reading["syntax_nodes"]


def check_probe(probe, digest):
    expect("probe emission", probe["trace_sha256"], digest)
    expect("trace control", probe["stock_trace"], "absent")
    expect("pilot outcome", probe.get("outcome"), "accept")
    phases = probe["phases"]
    same_members("phase coverage", set(phases), {"preflight", "concrete", "symbolic"})
    reference = None
    for phase in ("preflight", "concrete", "symbolic"):
        reading = phases[phase]
        check_reading(reading, ("syntax_nodes", "written_calls", "requests", "distinct_edges",
                                "terms", "bodies", "renamed", "analyses", "proof_roots"))
        for field in ("syntax_nodes", "terms"):
            if not reading[field]:
                raise Mismatch(f"no {field} in {phase}")
        if phase == "preflight":
            for field in ("bodies", "renamed", "analyses", "proof_roots"):
                expect("preflight " + field, reading[field], 0)
        elif not reading["bodies"]:
            raise Mismatch(f"no bodies in {phase}")
        current = check_pilot_graph(phase, reading)
        if reference is None:
            reference = current
        expect("written identities across phases", current, reference)
    expect("timing order", [trial["side"] for trial in probe["trials"]],
           ["stock", "instrument", "instrument", "stock"])
    for trial in probe["trials"]:
        expect("emission hash", trial["sha256"], digest)
        expect("emission status", trial["exit"], 0)
        check_reading(trial, ["process_ns"])
        if trial["side"] == "instrument":
            check_reading(trial["times_ns"], ["check", "lower", "emit"])


def empty_phase():
    return {"edges": [], "sites": [], "keys": [], "nodes": [], "origins": [], "mismatches": [],
            "bindings": [], "errors": [], "unmodeled": {}, "components": [], "arguments": [],
            "seeds": [], "eligible": [], "elapsed": {}, "work": {}, "prefix": {}}


def probe_fixture():
    # Three source positions and two specializations of the same two
    # calls. Local identifiers deliberately differ from source offsets.
    digest = "0" * 64
    phases = {}
    source = (HERE / "pilot.wf").read_bytes()
    start = source.index(b"leaf::<")
    sites = [[10, "call", 0, "pilot.wf", start],
             [11, "call", 0, "pilot.wf", source.index(b"leaf::<", start + 1)],
             [12, "call", 1, "pilot.wf", source.index(b"fork::<")]]
    for phase in ("preflight", "concrete", "symbolic"):
        symbolic = phase == "symbolic"
        edges = [["call", site, "fork", "leaf", caller, caller + 2]
                 for caller in ([0, 1] if symbolic else [0]) for site in (10, 11)]
        edges.append(["call", 12, "main", "fork", 4, 0])
        keys = [[4, 70, "main", []], [0, 71, "fork", [8]], [2, 72, "leaf", [9]]]
        nodes = [[8, "U8"], [9, "Box", 8]]
        origins = [["site", 12, 2]]
        if symbolic:
            keys.extend([[1, 71, "fork", [6]], [3, 72, "leaf", [7]]])
            nodes.extend([[6, "param", 71, 0], [7, "Box", 6]])
            origins.append(["symbolic", 71, 3])
        checked = phase != "preflight"
        phases[phase] = dict(empty_phase(), edges=edges, keys=keys, sites=deepcopy(sites), nodes=nodes,
                             origins=origins, syntax_nodes=50, written_calls=3, requests=len(edges),
                             distinct_edges=len(edges), terms=10, bodies=2 if checked else 0,
                             renamed=0, analyses=int(checked), proof_roots=0)
    trials = [dict(side=side, sha256=digest, exit=0, process_ns=100,
                   times_ns=dict(check=10, lower=20, emit=30))
              for side in ("stock", "instrument", "instrument", "stock")]
    return dict(trace_sha256=digest, stock_trace="absent", outcome="accept", phases=phases, trials=trials)


def damaged_probes():
    data = probe_fixture()
    for label, path, replacement in (
        ("pilot outcome", ("outcome",), "reject Fn6"),
        ("phase coverage", ("phases", "preflight"), None),
        ("absent analyses", ("phases", "preflight", "analyses"), None),
        ("request: missing", ("phases", "concrete", "edges", -1), ["call", 12, "other", "fork", 4, 0]),
        ("duplicate edge", ("phases", "symbolic", "edges", -1), ["call", 10, "fork", "leaf", 0, 2]),
        ("request: missing", ("phases", "preflight", "edges"), data["phases"]["preflight"]["edges"][:-1]),
        ("request: extra", ("phases", "concrete", "edges"),
         data["phases"]["concrete"]["edges"] + [["call", 11, "main", "fork", 4, 0]]),
        ("written position", ("phases", "concrete", "sites", 0, 4), 0),
        ("instance key", ("phases", "symbolic", "keys", 1, 3), [6]),
        ("argument identity", ("phases", "symbolic", "nodes", 3, 2), 8),
        ("implicit origins", ("phases", "symbolic", "origins", 0, 1), 10),
        ("duplicate edge", ("phases", "concrete", "edges", 1, 1), 10),
        ("request: missing", ("phases", "concrete", "edges", 1, 5), 3),
        ("request: missing", ("phases", "symbolic", "edges", 2, 4), 5),
        ("closed site", ("phases", "concrete", "sites", 2, 2), 0),
        ("edge kind", ("phases", "concrete", "edges", 0, 0), "bound"),
        ("mismatch rows", ("phases", "symbolic", "mismatches"), [["request", "missing", "a", "10", "b"]]),
        ("absent proof_roots", ("phases", "concrete", "proof_roots"), None),
        ("emission hash", ("trials", 0, "sha256"), "1" * 64),
        ("absent lower", ("trials", 1, "times_ns", "lower"), None),
    ):
        changed = deepcopy(data)
        parent = changed
        for element in path[:-1]:
            parent = parent[element]
        if replacement is None:
            del parent[path[-1]]
        else:
            parent[path[-1]] = replacement
        yield label, changed


def probe_controls():
    # Unit outcomes and structural decisions come from separate judgments.
    # An accepted unit can exceed a limit and a completed walk proves no
    # verdict about the unit's remaining checks.
    with TemporaryDirectory() as scratch:
        path = Path(scratch) / "unit-0.tsv"
        for verdict, decision in (("accept", "complete"), ("reject Fn6", "error")):
            tail = "1\t1\t1\t0\t0" if decision == "complete" else "test.wf:0"
            path.write_text(f"unit\ttest.wf\t{verdict}\nwalk\tconcrete\tA\t{decision}\t{tail}\n",
                            encoding="utf-8")
            unit, = trace_units([path])
            expect("unit verdict after walk", unit["outcome"], verdict)
            expect("walk decision", unit["phases"]["concrete"]["walks"]["A"]["outcome"], decision)
    yield "unit verdict independent of walk"
    digest = "0" * 64
    data = probe_fixture()
    check_probe(data, digest)
    for label, changed in damaged_probes():
        try:
            check_probe(changed, digest)
        except Mismatch as error:
            if not str(error).startswith(label):
                raise
            yield str(error)
        else:
            raise Mismatch(f"missed probe control {label}")


def term_children(tag, *rest):
    if tag in ("param", "value"):
        return []
    if tag.startswith("op"):
        return list(rest[2:4])
    if tag in ("nominal", "function"):
        return list(rest[1:])
    return list(rest)


def number(value):
    return int(value) if value.isdigit() else value


def trace_directory(directory):
    return trace_units(sorted(directory.glob("unit-*.tsv"), key=lambda path: int(path.stem.split("-")[1])))


def trace_units(paths):
    # Each checked unit, a module verdict or a bundle, writes one file.
    if not paths:
        raise Mismatch("missing compiler trace")
    units = []
    for path in paths:
        head, *lines = path.read_text(encoding="utf-8").splitlines()
        kind, label, verdict = head.split("\t")
        expect("unit row", kind, "unit")
        phases, cycles = {}, {}
        for line in lines:
            kind, phase, *values = line.split("\t")
            if phase not in ("preflight", "concrete", "symbolic"):
                raise Mismatch(f"unexpected phase {phase}")
            if kind == "cycle":
                site, arg, path_names = values
                if phase in cycles:
                    raise Mismatch("duplicate FN-6 rejection")
                cycles[phase] = [int(site), int(arg), path_names]
                continue
            row = phases.setdefault(phase, empty_phase())
            if kind == "edge":
                relation, site, name, callee, caller, target = values
                row["edges"].append([relation, int(site), name, callee, int(caller), int(target)])
            elif kind == "expected":
                relation, site, caller, target, count = values
                row.setdefault("expected", []).append([relation, int(site), int(caller), int(target), int(count)])
            elif kind == "site":
                site, relation, closed, file, offset = values
                row["sites"].append([int(site), relation, int(closed), file, int(offset)])
            elif kind == "key":
                instance, declaration, name, *arguments = values
                row["keys"].append([int(instance), int(declaration), name, list(map(int, arguments))])
            elif kind == "term":
                index, tag, *operands = values
                row["nodes"].append([int(index), tag, *map(number, operands)])
            elif kind == "origin":
                source, origin, instance = values
                row["origins"].append([source, int(origin), int(instance)])
            elif kind == "seed":
                source, origin, instance = values
                row["seeds"].append([source, int(origin), int(instance)])
            elif kind == "eligible":
                target, source, origin = values
                row["eligible"].append([int(target), source, int(origin)])
            elif kind == "component":
                caller, callee, name, actual, member, executed = values
                row["components"].append([int(caller), int(callee), name, actual, int(member), int(executed)])
            elif kind == "argument":
                row["arguments"].append(list(map(int, values)))
            elif kind in ("elapsed", "work"):
                limit, *numbers = values
                if limit in row[kind]:
                    raise Mismatch(f"duplicate {kind} for {limit}")
                if kind == "elapsed":
                    ns, = numbers
                    row[kind][limit] = int(ns)
                else:
                    row[kind][limit] = dict(zip(("attempts", "repeats", "new_terms"), map(int, numbers), strict=True))
            elif kind == "prefix":
                limit, status, target, *counts = values
                if limit in row["prefix"]:
                    raise Mismatch(f"duplicate prefix for {limit}")
                prefix = dict(zip(("width", "discovered", "expanded", "pairs", "edges", "attempts",
                                   "new_terms", "ns"), map(int, counts), strict=True))
                row["prefix"][limit] = dict(prefix, status=status, target=target)
            elif kind == "binding":
                row["bindings"].append(list(map(int, values)))
            elif kind == "mismatch":
                row["mismatches"].append(values)
            elif kind == "error":
                site, file, offset, value = values
                row["errors"].append([int(site), file, int(offset), value])
            elif kind == "fields":
                row["fields"] = list(map(int, values))
            elif kind == "limits":
                scope, *numbers = values
                if scope in row.get("limits", {}):
                    raise Mismatch(f"duplicate limits for {scope}")
                row.setdefault("limits", {})[scope] = dict(zip(("B", "C", "targets", "pairs", "outside"),
                                                               map(int, numbers), strict=True))
            elif kind == "walk":
                limit, outcome, *rest = values
                if limit in row.get("walks", {}) or outcome not in ("complete", "excess", "error"):
                    raise Mismatch(f"invalid walk {limit} {outcome}")
                walk = {"outcome": outcome}
                if outcome == "error":
                    walk["site"] = rest[0]
                else:
                    walk.update(zip(("distinct_keys", "expanded_keys", "expansions", "edges", "pending"),
                                    map(int, rest[:5]), strict=True))
                if outcome == "excess":
                    name, callable_, origin, vectors, paths, target = rest[5:]
                    walk.update(target=name, declaration=int(target), function=callable_ == "1",
                                origin=origin, vectors=int(vectors),
                                paths=paths.split(";"))
                row.setdefault("walks", {})[limit] = walk
            elif kind == "unmodeled":
                row["unmodeled"][values[0]] = int(values[1])
            elif kind == "counts" and "syntax_nodes" not in row:
                fields = ("syntax_nodes", "written_calls", "requests", "distinct_edges", "terms",
                          "bodies", "renamed", "analyses", "proof_roots")
                row.update(zip(fields, map(int, values), strict=True))
            else:
                raise Mismatch(f"unexpected row {kind} in {phase}")
        units.append({"label": label, "outcome": verdict, "phases": phases, "cycles": cycles})
    return units


def check_request_rows(reading):
    # The model supplies the logical edges. The observer supplies independent
    # edge identities and the number of arrivals before deduplication.
    expected = {}
    identities = set()
    for kind, site, caller, target, count in reading.get("expected", []):
        logical = kind, site, caller, target
        if logical in identities:
            raise Mismatch(f"duplicate prediction {logical}")
        identities.add(logical)
        if type(count) is not int or count < 0:
            raise Mismatch("invalid request multiplicity")
        if kind == "supply":
            expect("derived supply", count, 0)
        elif count == 0:
            if kind not in ("field", "operand"):
                raise Mismatch(f"missing arrival for {kind} at {site}")
            kind = "cached-" + kind
        key = kind, site, caller, target
        expected[key] = count
    actual = [(kind, site, a, b) for kind, site, _, _, a, b in reading["edges"]]
    actual.extend(("binding", site, -1, target) for site, target in reading["bindings"])
    same_members("request coverage", set(actual), set(expected))
    expect("unique requests", len(actual), len(expected))
    expect("request count", reading["requests"], sum(expected.values()))
    formed = sum(kind == "field" for kind, *_ in actual)
    reused = sum(kind == "cached-field" for kind, *_ in actual)
    expect("field coverage", reading["fields"], [formed + reused, formed, reused])


def check_pilot_support(phase, reading):
    # Include the library and prelude in the independent pilot oracle, even
    # on the earlier download without per-key event multiplicities. Static
    # signatures use closed applications in every view. Selector preflight
    # also forms the two map-scan headers, with two repeated arrivals.
    support = []
    for site, kind, closed, file, _ in reading["sites"]:
        if file == "pilot.wf":
            continue
        if kind == "field":
            support.append(("field" if phase == "preflight" else "cached-field", site))
        elif closed or phase == "symbolic":
            support.append(("nominal", site))
        elif phase == "preflight" and file in ("prelude/map_scan.wf", "prelude/map_scan_within.wf"):
            support.append(("selector", site))
    found = [(kind, site) for kind, site, *_ in reading["edges"] if kind != "call"]
    expect("request coverage", sorted(found), sorted(support))
    expect("pilot bindings", reading["bindings"], [])
    distinct = sum(kind != "cached-field" for kind, *_ in reading["edges"])
    expect("request count", reading["requests"], distinct + (2 if phase == "preflight" else 0))


def check_observed(reading):
    # Rebuild origin propagation from the archive alone. Materialization
    # uses a parameter slot. Selectors have no body, and each resulting
    # nominal has its own seed. Only the other relations carry origins.
    nodes = {i: values for i, *values in reading["nodes"]}
    names = {i: name for i, _, name, _ in reading["keys"]}
    keys = {i: (decl, args) for i, decl, _, args in reading["keys"]}
    sites = {i: (kind, closed) for i, kind, closed, _, _ in reading["sites"]}
    expect("distinct nodes", len(nodes), len(reading["nodes"]))
    expect("distinct sites", len(sites), len(reading["sites"]))
    expect("distinct edges", len(set(map(tuple, reading["edges"]))), len(reading["edges"]))
    expect("raw call edges", sum(row[0] in ("call", "operand", "bound") for row in reading["edges"]),
           reading["distinct_edges"])
    for site, target in reading["bindings"]:
        if target not in keys or site not in sites:
            raise Mismatch("unresolved binding")
    minimum = len(reading["bindings"]) + sum(row[0] not in ("supply", "cached-field", "cached-operand")
                                            for row in reading["edges"])
    if reading["requests"] < minimum:
        raise Mismatch(f"request count below {minimum} distinct observations")
    for _, args in keys.values():
        if not all(i in nodes for i in args):
            raise Mismatch("missing argument term")
    for i, shape in nodes.items():
        if not all(child in nodes and child < i for child in term_children(*shape)):
            raise Mismatch("invalid child ID")
    outgoing = {}
    for kind, site, caller, callee, a, b in reading["edges"]:
        expect("requester", names[a], caller)
        expect("requested", names[b], callee)
        if kind == "materialize":
            decl, args = keys[b]
            expect("actual in slot", nodes[keys[a][1][site]], ["function", decl, *args])
            continue
        written, closed = sites[site]
        if kind == "selector":
            expect("selector application", written, "nominal")
            continue
        expect("request site kind", kind.removeprefix("cached-"), written)
        outgoing.setdefault(a, []).append((site, closed, b))
    reached, charged = set(), set()
    pending = list(map(tuple, reading["seeds"]))
    while pending:
        origin, source, i = pending.pop()
        if (origin, source, i) in reached:
            continue
        reached.add((origin, source, i))
        for site, closed, successor in outgoing.get(i, []):
            if closed:
                pending.append(("site", site, successor))
            else:
                charged.add((origin, source, successor))
                pending.append((origin, source, successor))
    same_members("propagated origins", set(map(tuple, reading["origins"])), charged)


def check_prefix(reading):
    panel = [1, 2, 3, 4, 5, 6, 8]
    expected = {"A" if k == 1 and x == "B" else f"{x}({k})": (x, k) for x in "BC" for k in panel}
    same_members("producer coverage", set(reading["prefix"]), set(expected))
    for limit, (kind, k) in expected.items():
        row = reading["prefix"][limit]
        if row["status"] == "continue":
            expect("no early witness", row["width"], 0)
            expect("completed producers", row["expanded"], row["discovered"])
        elif row["status"] == "excess":
            if row["width"] <= k or k >= reading["limits"]["all"][kind]:
                raise Mismatch(f"invalid early {limit} refusal at {row['target']}")
        else:
            raise Mismatch(f"unknown producer outcome {limit}")


def check_panel(reading):
    """Recover thresholds from actual arrivals and the written eligibility rows."""
    if reading["unmodeled"] or reading["mismatches"] or reading["errors"]:
        raise Mismatch("unreconciled graph")
    check_observed(reading)
    eligible, arrivals, unions = {}, {}, {}
    keys = {i: (decl, tuple(args)) for i, decl, _, args in reading["keys"]}
    expect("key ids", len(keys), len(reading["keys"]))
    expect("distinct keys", len(set(keys.values())), len(keys))
    for target, kind, source in reading["eligible"]:
        eligible.setdefault(target, set()).add((kind, source))
    expect("eligible identities", sum(map(len, eligible.values())), len(reading["eligible"]))
    for kind, source, instance in reading["origins"]:
        target, args = keys[instance]
        if (kind, source) not in eligible.get(target, ()):
            raise Mismatch(f"unknown eligible origin {kind} {source} for {target}")
        arrivals.setdefault((target, kind, source), set()).add(args)
        unions.setdefault(target, set()).add(args)
    expect("unique origin rows", sum(map(len, arrivals.values())), len(reading["origins"]))
    b = max([1, *map(len, arrivals.values())])
    c = max([1, *((len(vs) + len(eligible[d]) - 1) // len(eligible[d]) for d, vs in unions.items())])
    expect("least limits", reading["limits"]["all"],
           dict(B=b, C=c, targets=len(unions), pairs=len(arrivals), outside=0))
    panel = {1, 2, 4, 8, b, c, max(1, b - 1), max(1, c - 1), b + 1, c + 1}
    limits = {("A" if k == 1 else f"B({k})"): (k, b) for k in panel}
    limits.update({f"C({k})": (k, c) for k in panel})
    same_members("walk coverage", set(reading["walks"]), set(limits))
    same_members("walk counters", set(reading["work"]), set(limits))
    same_members("traversal times", set(reading["elapsed"]), set(limits) | {"complete"})
    for limit, (k, minimum) in limits.items():
        walk = reading["walks"][limit]
        expect(limit, walk["outcome"], "complete" if k >= minimum else "excess")
        if k >= minimum:
            expect("pending", walk["pending"], 0)
            expect("expanded keys", walk["expanded_keys"], walk["distinct_keys"])
            continue
        target = walk["declaration"]
        allowed = k * (len(eligible[target]) if limit.startswith("C") else 1)
        expect("first excess", walk["vectors"], allowed + 1)
        expect("excess paths", len(walk["paths"]), allowed + 1)
        if not all(walk["paths"]) or walk["expanded_keys"] > walk["distinct_keys"]:
            raise Mismatch("incomplete refusal")


def readable(reading):
    # Render keys and origins by structure and source position, so an oracle
    # never depends on the local IDs of one trace.
    nodes = {index: values for index, *values in reading["nodes"]}
    names = {decl: name for _, decl, name, _ in reading["keys"]}

    def term(index):
        tag, *rest = nodes[index]
        if tag == "param":
            return f"${names.get(rest[0], rest[0])}.{rest[1]}"
        if tag == "value":
            return str(rest[1])
        if tag.startswith("op"):
            return f"({term(rest[2])}{tag[2:]}{term(rest[3])})"
        if tag in ("nominal", "function"):
            head, children = (names.get(rest[0], f"N{rest[0]}"), rest[1:])
        else:
            head, children = tag, rest
        return head + (f"<{','.join(map(term, children))}>" if children else "")

    keys = {i: f"{name}<{','.join(map(term, args))}>" for i, _, name, args in reading["keys"]}
    sites = {site: offset for site, _, _, _, offset in reading["sites"]}
    origins = set()
    for kind, source, instance in reading["origins"]:
        where = sites.get(source, source) if kind == "site" else names.get(source, source)
        origins.add((kind, where, keys[instance]))
    return keys, origins


def reached_terms(reading, functions):
    # The terms of the named functions' keys, apart from the library's.
    table = {index: values for index, *values in reading["nodes"]}
    reached, pending = set(), [arg for _, _, name, args in reading["keys"] if name in functions for arg in args]
    while pending:
        index = pending.pop()
        if index not in reached:
            reached.add(index)
            pending.extend(term_children(*table[index]))
    return reached


CHAINS = {"distinct": ("Box", "Option"), "duplicate": ("Box", "Box"), "single": ("Box",)}


def chain_source(constructors):
    # Two levels distinguish an open request in a reused body from a
    # closed root. The same declaration order and entry apply to all arms.
    declarations = []
    for name, child in (("leaf", None), ("middle", "leaf"), ("start", "middle")):
        calls = "".join(f"  {child}::<{head}<T>>();\n" for head in constructors) if child else ""
        declarations.append(f"fn {name}<T>() -> result: unit pure {{\n{calls}  return unit;\n}}\n")
    declarations.append("""fn main() -> status: std::process::ExitStatus pure {
  start::<u8>();
  return std::process::exit_status(code: 0_u8);
}
""")
    return "\n".join(declarations).encode()


CYCLES = {
    "fn6-neg-caller-parameter-in-cycle": ("Grow", b"Grow<Box<T>>"),
    "fn6-neg-permuted-cycle": ("permute", b"permute::<B, A>"),
    "fn6-neg-growing-function-argument": ("nested", b"nested::<fn nested"),
}
CLOSED = "fn6-pos-closed-term-callback-cycle"
CASES = HERE.parents[2] / "tests/conformance/cases"
FIXTURES = {
    **{name: ([CASES / (name + ".wf")], None) for name in (*CYCLES, CLOSED)},
    **{name: (["chain.wf"], None) for name in CHAINS},
    "sources": (["small/sources.wf"], None),
    "disjoint": (["small/sources.wf"], None),
    "reset": (["small/reset.wf"], None),
    "repeated": (["small/repeated.wf"], None),
    "circuit": (["small/circuit.wf", "small/unsatisfiable.wf"], None),
    "circuit-error": (["small/circuit.wf", "small/one-error.wf"], None),
    "callback-uncalled": ("callback/uncalled.wf", "modules"),
    "callback-called": ("callback/called.wf", "modules"),
}


def offset(file, text):
    return (HERE / file).read_bytes().index(text)


def concrete_unit(units, file, without=None):
    # A module's logical paths may carry its directory. A composition unit
    # holds every module's bodies; a module verdict holds its own.
    named = lambda label, name: any(path == name or path.endswith("/" + name) for path in label.split(","))
    matching = [unit for unit in units if named(unit["label"], file) and unit["outcome"] != "retry"
                and not (without and named(unit["label"], without))]
    expect(f"units for {file}" + (f" without {without}" if without else ""), len(matching), 1)
    return matching[0]


def check_fixtures(results):
    same_members("fixtures", set(results), set(FIXTURES))
    for name, result in results.items():
        expect(f"{name} diagnostic", result["matching_output"], True)
        expect(f"{name} instrument", result["instrument_exit"], result["stock"]["exit"])
        expect(f"{name} verdict", result["stock"]["exit"], int(name in ("circuit-error", "callback-called", *CYCLES)))
        check_reading(result, ["stock_ns", "traced_ns"])
        if not result["stock"]["exit"]:
            check_products(name, result)
        elif "emit" in result or "native" in result:
            raise Mismatch(f"{name} rejected input produced code")
        for unit in result["units"]:
            for phase, reading in unit["phases"].items():
                if reading["mismatches"]:
                    raise Mismatch(f"{name} {phase} mismatch rows: {reading['mismatches'][0]}")
    for name, (decl, spelling) in CYCLES.items():
        unit = concrete_unit(results[name]["units"], name + ".wf")
        expect(f"{name} outcome", unit["outcome"], "reject Fn6")
        expect(f"{name} no discovery", unit["phases"], {})
        source = (CASES / (name + ".wf")).read_bytes()
        site, arg, path = unit["cycles"]["concrete"]
        expect(f"{name} cycle", path, f"{decl}>{decl}")
        expect(f"{name} site", site, source.index(spelling))
        if not site < arg < site + len(spelling) or "FN-6" not in str(results[name]["stock"]):
            raise Mismatch(f"{name} argument")
    reading = concrete_unit(results[CLOSED]["units"], CLOSED + ".wf")["phases"]["concrete"]
    keys, _ = readable(reading)
    expect("closed callbacks", sorted(key for key in keys.values() if key.startswith("apply<")),
           ["apply<U64,inner>", "apply<U64,outer>"])
    expect("bound callback invocations",
           sorted((keys[a], keys[b]) for kind, _, _, _, a, b in reading["edges"] if kind == "bound"),
           [("apply<U64,inner>", "inner<>"), ("apply<U64,outer>", "outer<>")])
    for name, width, nsites in (("distinct", 2, 2), ("duplicate", 1, 2), ("single", 1, 1)):
        reading = concrete_unit(results[name]["units"], "chain.wf")["phases"]["concrete"]
        ids = {i for i, _, target, _ in reading["keys"] if target in ("start", "middle", "leaf")}
        expect(f"{name} step keys", len(ids), 1 + width + width ** 2)
        calls = [row for row in reading["edges"] if row[0] == "call" and row[4] in ids]
        expect(f"{name} calls", len(calls), nsites * (1 + width))
        expect(f"{name} sites", len({row[1] for row in calls}), 2 * nsites)
        expect(f"{name} B", reading["limits"]["functions"]["B"], width ** 2)
        check_panel(reading)
    # Each oracle states the origins of the fixture's own functions. Nominal
    # keys and the library's seeds have their own rows.
    def origins(result, file, functions):
        keys, found = readable(concrete_unit(result["units"], file)["phases"]["concrete"])
        return keys, {row for row in found if row[2].split("<")[0] in functions}

    keys, found = origins(results["sources"], "sources.wf", {"leaf", "two", "one"})
    s, t = offset("small/sources.wf", b"two::<"), offset("small/sources.wf", b"one::<")
    same_members("sources origins", found,
                 {("site", s, "leaf<U8>"), ("site", s, "leaf<U16>"), ("site", t, "leaf<U8>")})

    _, disjoint = origins(results["disjoint"], "sources.wf", {"leaf", "two", "one"})
    same_members("disjoint origins", disjoint,
                 {("site", s, "leaf<U8>"), ("site", s, "leaf<U16>"), ("site", t, "leaf<U32>")})
    for name, least in (("sources", 1), ("disjoint", 2)):
        reading = concrete_unit(results[name]["units"], "sources.wf")["phases"]["concrete"]
        sites = {i: start for i, _, _, file, start in reading["sites"] if file == "sources.wf"}
        leaf, = {decl for _, decl, target, _ in reading["keys"] if target == "leaf"}
        expect(name + " eligible", sorted((kind, sites[index]) for decl, kind, index in reading["eligible"]
                                          if decl == leaf), [("site", s), ("site", t)])
        expect(name + " B", reading["limits"]["all"]["B"], 2)
        expect(name + " C", reading["limits"]["all"]["C"], least)
        check_panel(reading)

    keys, found = origins(results["reset"], "reset.wf", {"reset"})
    r = offset("small/reset.wf", b"reset::<u8")
    same_members("reset origins", found,
                 {("site", r, "reset<U16,U8>"), ("site", r, "reset<U8,U16>"), ("site", r, "reset<U16,U16>")})
    expect("reset instances", sorted(k for k in keys.values() if k.startswith("reset<")),
           ["reset<U16,U16>", "reset<U16,U8>", "reset<U8,U16>", "reset<U8,U8>"])

    reading = concrete_unit(results["repeated"]["units"], "repeated.wf")["phases"]["concrete"]
    keys, found = readable(reading)
    found = {row for row in found if row[2].split("<")[0] in {"start", "middle", "leaf"}}
    reached = reached_terms(reading, {"start", "middle", "leaf"})
    pairs = [values for index, tag, *values in reading["nodes"] if tag == "nominal" and index in reached]
    expect("pair declaration", len({decl for decl, *_ in pairs}), 1)
    names = {decl: name for _, decl, name, _ in reading["keys"]}
    n = names.get(pairs[0][0], f"N{pairs[0][0]}")
    p = offset("small/repeated.wf", b"start::<")
    same_members("repeated origins", found,
                 {("site", p, f"middle<{n}<U8,U8>>"), ("site", p, f"leaf<{n}<{n}<U8,U8>,{n}<U8,U8>>>")})
    # One node per level, each with two links to the level below.
    expect("shared pair nodes", len(pairs), 2)
    expect("shared pair links", all(len(children) == 2 and len(set(children)) == 1
                                    for _, *children in pairs), True)

    keys, found = origins(results["circuit"], "circuit.wf", {"assignments", "evaluate", "product", "terminal", "get"})
    m = offset("small/circuit.wf", b"assignments::<")
    expected = {("site", m, f"evaluate<{x},{y}>") for x, y in ((0, 0), (0, 1), (1, 1), (1, 0))}
    expected |= {("site", m, "product<0,1>"), ("site", m, "product<1,0>"),
                 ("site", m, "terminal<0>"), ("site", m, "get<255>")}
    same_members("circuit origins", found, expected)
    expect("circuit verdict", results["circuit"]["stock"]["exit"], 0)

    unit = concrete_unit(results["circuit-error"]["units"], "circuit.wf")
    expect("terminal outcome", unit["outcome"], "reject Const1")
    error = unit["phases"]["concrete"]["errors"]
    expect("terminal error", [(file, start, value) for _, file, start, value in error],
           [("circuit.wf", offset("small/circuit.wf", b"get::<255"), "256")])
    stock = results["circuit-error"]["stock"]
    if stock["exit"] == 0 or "CONST-1" not in stock["stdout"] + stock["stderr"]:
        raise Mismatch("terminal verdict: stock compiler did not reject under CONST-1")

    supplied = {}
    for variant, called in (("callback-uncalled", False), ("callback-called", True)):
        result = results[variant]
        # MOD-8: each module's verdict reads only the interfaces it names.
        lines = result["stock"]["stdout"].splitlines()
        expect(f"{variant} module verdicts", [line for line in lines if line.startswith(("pkg::relay:", "pkg:"))],
               ["pkg::relay: accepted", "pkg: accepted"])
        entry = (result["entry"]["stdout"].splitlines() or [""])[0]
        expect("entry exit", result["entry"]["exit"], int(called))
        if called:
            if not entry.startswith("small: rejected") or "error[STOR-8]" not in entry:
                raise Mismatch(f"callback entry: called actual passed no_heap: {entry}")
            if 'path: ["pkg::main", "pkg::relay::forward", "pkg::allocate"]' not in result["entry"]["stdout"]:
                raise Mismatch("missing execution path through forward")
        else:
            expect("callback entry", entry, "small: accepted")
        edges = lambda reading: sorted((kind, keys[caller], keys[callee])
                                       for kind, _, _, _, caller, callee in reading["edges"])
        reading = concrete_unit(result["units"], "main.wf", without="relay.wf")["phases"]["concrete"]
        keys, _ = readable(reading)
        def component(record):
            return [(member, executed) for _, _, sender, actual, member, executed in record["components"]
                    if sender == "forward" and actual == "allocate"]
        expect(f"{variant} caller component", component(reading), [(1, 0)])
        supplied[variant] = edges(reading)
        if ("supply", "main<>", "allocate<>") not in supplied[variant]:
            raise Mismatch(f"{variant}: no supply edge from main to allocate")
        composed = [unit for unit in result["units"] if "relay.wf" in unit["label"]]
        reading = concrete_unit(composed, "main.wf")["phases"]["concrete"]
        keys, _ = readable(reading)
        expect(f"{variant} composed component", component(reading), [(1, int(called))])
        executed = ("bound", "forward<allocate>", "allocate<>") in edges(reading)
        expect(f"{variant} execution edge", executed, called)
    expect("caller graph across implementations", supplied["callback-called"], supplied["callback-uncalled"])


def fixture_controls(results):
    # Damage the actual traces one fault at a time. Each must fail its own
    # oracle, and the undamaged traces must pass first.
    check_fixtures(results)

    def concrete(data, name, file):
        return concrete_unit(data[name]["units"], file)["phases"]["concrete"]

    def lost_origin(data):
        concrete(data, "sources", "sources.wf")["origins"].pop()

    def lost_step(data):
        reading = concrete(data, "distinct", "chain.wf")
        reading["keys"].remove(next(row for row in reading["keys"] if row[2] == "leaf"))

    def duplicate_arrival(data):
        reading = concrete(data, "duplicate", "chain.wf")
        reading["edges"].append(next(edge for edge in reading["edges"] if edge[2] == "main"))

    def lost_closed_site(data):
        reading = concrete(data, "single", "chain.wf")
        site = next(s for s in reading["sites"] if s[3] == "chain.wf" and s[2])
        site[2] = 0

    def wrong_threshold(data):
        concrete(data, "distinct", "chain.wf")["limits"]["all"]["C"] = 1

    def false_complete(data):
        concrete(data, "distinct", "chain.wf")["walks"]["A"]["outcome"] = "complete"

    def wrong_reset(data):
        row = concrete(data, "reset", "reset.wf")["origins"][0]
        row[0], row[1] = "ordinary", -1

    def lost_sharing(data):
        reading = concrete(data, "repeated", "repeated.wf")
        nodes, reached = reading["nodes"], reached_terms(reading, {"start", "middle", "leaf"})
        pairs = {node[0] for node in nodes if node[1] == "nominal" and node[0] in reached}
        outer = next(node for node in nodes if node[0] in pairs and node[3] in pairs)
        inner = next(node for node in nodes if node[0] == outer[3])
        copy = [max(node[0] for node in nodes) + 1, *inner[1:]]
        nodes.append(copy)
        outer[-1] = copy[0]

    def missed_error(data):
        concrete(data, "circuit-error", "circuit.wf")["errors"].clear()

    def merged_vectors(data):
        reading = concrete(data, "circuit", "circuit.wf")
        keys, _ = readable(reading)
        evaluate = sorted(i for i, key in keys.items() if key.startswith("evaluate<"))
        for row in reading["origins"]:
            if row[2] == evaluate[1]:
                row[2] = evaluate[0]

    def caller_graph(data):
        edges = concrete_unit(data["callback-called"]["units"], "main.wf", without="relay.wf")["phases"]["concrete"]["edges"]
        edges.append(["bound", *edges[0][1:]])

    def lost_execution(data):
        units = [unit for unit in data["callback-called"]["units"] if "relay.wf" in unit["label"]]
        reading = concrete_unit(units, "main.wf")["phases"]["concrete"]
        reading["edges"] = [edge for edge in reading["edges"] if edge[0] != "bound"]

    def lost_component(data):
        units = data["callback-uncalled"]["units"]
        reading = concrete_unit(units, "main.wf", without="relay.wf")["phases"]["concrete"]
        reading["components"].clear()

    def spurious_execution(data):
        units = [unit for unit in data["callback-uncalled"]["units"] if "relay.wf" in unit["label"]]
        reading = concrete_unit(units, "main.wf")["phases"]["concrete"]
        for row in reading["components"]:
            row[-1] = 1

    def missing_unit(data):
        data["sources"]["units"] = []

    def mismatch(data):
        concrete(data, "reset", "reset.wf")["mismatches"].append(["request", "missing", "a", "1", "b"])

    for label, change in (("distinct step keys", lost_step), ("least limits", wrong_threshold),
                          ("distinct edges", duplicate_arrival), ("propagated origins", lost_closed_site),
                          ("A:", false_complete), ("sources origins", lost_origin), ("reset origins", wrong_reset),
                          ("shared pair nodes", lost_sharing), ("terminal error", missed_error),
                          ("circuit origins", merged_vectors),
                          ("caller graph across implementations", caller_graph),
                          ("callback-uncalled caller component", lost_component),
                          ("callback-uncalled composed component", spurious_execution),
                          ("callback-called execution edge", lost_execution),
                          ("units for sources.wf", missing_unit), ("reset concrete mismatch rows", mismatch)):
        changed = deepcopy(results)
        change(changed)
        try:
            check_fixtures(changed)
        except Mismatch as error:
            if not str(error).startswith(label):
                raise
            yield str(error)
        else:
            raise Mismatch(f"missed fixture control {label}")


# Real programs through the same instrument: each must give the stock
# compiler's verdict. Their units are summarized; their rows stay in the
# published archive.
BUNDLES = {
    "indexed-membership": ["indexed-store.wf", "indexed-membership-program.wf"],
    "hash-map": ["hash-map-program.wf"],
}
ENTRIES = {
    "firn": ("firn-test", "firn/modules.wfg", "firn", ["--par", "--par-call-grain", "off"]),
    "halo": ("halo-e2e", "tests/halo-e2e/modules.wfg", "test", []),
}
CONTAINERS = HERE.parents[2] / "tests/programs/containers"


def pins():
    return {name: commit for line in (HERE.parents[2] / ".github/measure-programs.pin").read_text().splitlines()
            if line and not line.startswith("#") for name, _, commit in [line.split()]}


# The indexed program exercises exactly two payload bindings and four
# store ceilings. Generate private copies only. No library or published
# signature changes, and the original test oracle and main are retained.
def indexed_rewrite(close_stores):
    store, client = BUNDLES["indexed-membership"]
    texts = {f: (CONTAINERS / f).read_text() for f in (store, client)}

    def definition(file, name):
        start = texts[file].index(f"fn {name}<")
        return texts[file][start:texts[file].index("\n}", start) + 2]

    trace = definition(client, "indexed_trace")
    variants = []
    for binding, tag, payload, function in (("IndexedDropPayload", "drop", "Box<IndexedChild>", "indexed_child"),
                                             ("IndexedWidePayload", "wide", "IndexedWide", "indexed_wide")):
        name = "indexed_trace_" + tag
        body = trace.replace("indexed_trace<interface IndexedPayload<T>>", name)
        body = body.replace("IndexedPayload<T>", binding)
        for operation in ("make", "read", "consume"):
            selected = function if operation == "make" else function + "_" + operation
            body = body.replace("IndexedPayload::" + operation, selected)
        variants.append(re.sub(r"\bT\b", payload, body))
        texts[client] = texts[client].replace(f"indexed_trace::<{binding}>", name)
    texts[client] = texts[client].replace(trace, "\n\n".join(variants))
    if close_stores:
        # Specialize only the capacity. T, callback, environment and
        # generation limit remain generic. Detach has other general users.
        for operation, ceilings in (("detach", (0, 2, 8)), ("expire", (0, 2, 8)), ("free", (0, 1, 2, 8))):
            name = "record_store_" + operation
            template = definition(store, name)
            variants = [template] if operation == "detach" else []
            for n in ceilings:
                local = f"{name}_at_{n}"
                body = template.replace("fn " + name + "<", "fn " + local + "<")
                body = body.replace("const ceiling: u64, ", "")
                body = body.replace("let absent = ceiling;", f"let absent = {n}_u64;")
                body = body.replace("record_store_detach::<T, ceiling, generation_limit>",
                                    f"record_store_detach_at_{n}::<T, generation_limit>")
                variants.append(re.sub(r"\bceiling\b", str(n), body))
                if operation != "detach":
                    # Each operation's call and complete argument list are
                    # on one line. Keep nested callback arguments intact.
                    texts[client] = re.sub(rf"{name}::<([^\n(]+), {n}, ([012])>\(",
                                           rf"{local}::<\g<1>, \g<2>>(", texts[client])
            texts[store] = texts[store].replace(template, "\n\n".join(variants))
        for name in ("record_store_free", "record_store_expire"):
            if name + "::<" in texts[client]:
                raise Mismatch("incomplete capacity specialization of " + name)
    return {file: text.encode() for file, text in texts.items()}


def window_source(kind):
    # Two windows need two implicit free_empty vectors. Factoring their
    # creation into open helpers preserves the origin. Closing both calls
    # gives the helpers independent written origins.
    helper = """fn one<T>() -> result: unit pure {
  let cells = slots_new::<T, 1>();
  free_empty(window: move cells);
  return unit;
}

"""
    pair = """fn pair<A, B>() -> result: unit pure {
  let a = slots_new::<A, 1>();
  let b = slots_new::<B, 1>();
  free_empty(window: move a);
  free_empty(window: move b);
  return unit;
}

"""
    prefix, calls = pair, "  pair::<u8, u16>();"
    if kind == "window-unrelated":
        # The ordinary entry never calls other. Its two sites reproduce
        # existing vectors, changing only the pooled allowance.
        prefix += """fn other() -> result: unit pure {
  pair::<u8, u16>();
  pair::<u8, u16>();
  return unit;
}

"""
    elif kind == "window-split":
        prefix = helper + """fn pair<A, B>() -> result: unit pure {
  one::<A>();
  one::<B>();
  return unit;
}

"""
    elif kind == "window-closed":
        prefix, calls = helper, "  one::<u8>();\n  one::<u16>();"
    return (prefix + "fn main() -> status: std::process::ExitStatus pure {\n" + calls +
            "\n  return std::process::exit_status(code: 0_u8);\n}\n").encode()


def rewrite_inputs():
    return {"trace-closed": indexed_rewrite(False), "stores-closed": indexed_rewrite(True),
            **{name: {"windows.wf": window_source(name)}
               for name in ("window", "window-unrelated", "window-split", "window-closed")}}


def workloads(scratch):
    # The unit of compilation is a source bundle or a graph entry. The
    # program suffix alone also matches fragments of two-file bundles.
    for name, sources in BUNDLES.items():
        yield name, CONTAINERS, sources
    for name, files in rewrite_inputs().items():
        root = scratch / "rewrites" / name
        root.mkdir(parents=True)
        for filename, source in files.items():
            (root / filename).write_bytes(source)
        yield name, root, list(files)
    for name, (_, graph, entry, _) in ENTRIES.items():
        yield name, Path(os.environ[f"EXPANSION_{name.upper()}"]), ["--graph", graph, "--entry", entry]


def source_identity(root, names):
    return identify({name: (root / name).read_bytes() for name in names})


def identify(sources):
    # Frame the relative names, lengths and digests as JSON so concatenating
    # two records can never give the same input as a single record.
    records = []
    for name, data in sources.items():
        records.append((name, len(data), sha256(data).hexdigest()))
    if not records:
        raise Mismatch("empty source")
    return dict(records=len(records), bytes=sum(row[1] for row in records),
                sha256=sha256(json.dumps(records, separators=(",", ":")).encode()).hexdigest())


def sources_in(root):
    return sorted(p.relative_to(root).as_posix() for p in root.rglob("*")
                  if p.is_file() and p.suffix in (".wf", ".wfm", ".wfg"))


def summarize(units):
    summary = []
    for unit in units:
        files = unit["label"].split(",")
        phases = {}
        for phase, reading in unit["phases"].items():
            relations = {}
            for relation, direction, *_ in reading["mismatches"]:
                relations[f"{relation} {direction}"] = relations.get(f"{relation} {direction}", 0) + 1
            phases[phase] = {key: reading.get(key) for key in (
                "syntax_nodes", "written_calls", "requests", "distinct_edges", "terms", "bodies", "unmodeled",
                "renamed", "analyses", "proof_roots", "fields", "errors", "limits", "walks", "work", "elapsed", "prefix")}
            phases[phase].update(mismatches=relations, first_mismatches=reading["mismatches"][:4])
        summary.append({"first": files[0], "files": len(files), "outcome": unit["outcome"], "phases": phases,
                        "cycles": unit["cycles"], "label_sha256": sha256(unit["label"].encode()).hexdigest()})
    return summary


def runner(root):
    environment = dict(os.environ, LC_ALL="C")
    for key in ("EXPANSION_TRACE", "EXPANSION_TIMES"):
        environment.pop(key, None)

    def execute(binary, command, **extra):
        started = time.monotonic_ns()
        done = subprocess.run(["taskset", "-c", environment["MEASURE_CORE"], binary, *command], cwd=root,
                              env=dict(environment, **extra), capture_output=True, timeout=900)
        ns = time.monotonic_ns() - started
        return done, dict(exit=done.returncode, ns=ns, stdout_sha256=sha256(done.stdout).hexdigest(),
                          stderr_sha256=sha256(done.stderr).hexdigest())

    return execute


def products(scratch, stock, instrument, name, run, flags, arguments):
    result = {}
    # Time emission apart from the detailed trace. Read and hash the LLVM
    # outside the compiler process interval, using the same path on both sides.
    result["emit"] = {}
    for label, compiler in (("stock", stock), ("instrument", instrument)):
        command = [*flags, *arguments, "--emit-llvm"]
        text = scratch / f"{name}.ll"
        if "--graph" in arguments:
            command.extend(["-o", str(text)])
        timing = scratch / f"times-{name}.tsv"
        extra = {"EXPANSION_TIMES": str(timing)} if label == "instrument" else {}
        done, reading = run(compiler, command, **extra)
        result["emit"][label] = reading
        if done.returncode:
            reading["diagnostic"] = done.stderr.decode("utf-8", "replace")[:1200]
            continue
        module = text.read_bytes() if "--graph" in arguments else done.stdout
        if "--graph" in arguments:
            text.unlink()
        reading.update(llvm_bytes=len(module), llvm_sha256=sha256(module).hexdigest(),
                       definitions=sum(line.startswith(b"define ") for line in module.splitlines()))
        if label == "instrument":
            reading["times_ns"] = read_times(timing)
    image = scratch / f"{name}.program"
    built, result["native"] = run(stock, [*flags, *arguments, "-o", str(image)])
    if built.returncode:
        result["native"]["diagnostic"] = built.stderr.decode("utf-8", "replace")[:1200]
    else:
        sizes = subprocess.check_output(["size", "-A", image], text=True)
        text_size, = [int(line.split()[1]) for line in sizes.splitlines() if line.split()[:1] == [".text"]]
        result["native"].update(text_bytes=text_size, program_bytes=image.stat().st_size)
        if name not in ENTRIES:
            executed, _ = run(image, [])
            result["native"].update(status=executed.returncode, silent=not executed.stdout and not executed.stderr)
    return result


def run_workload(scratch, stock, instrument, name, root, arguments):
    run = runner(root)
    result = {"arguments": arguments}
    if name in ENTRIES:
        program, _, _, flags = ENTRIES[name]
        result["pin"] = pins()[program]
        result["source"] = source_identity(root, sources_in(root))
    else:
        flags = []
        result["source"] = source_identity(root, arguments)
    trace = scratch / "traces" / name
    trace.mkdir(parents=True)
    stock_check, result["stock"] = run(stock, ["--check", *arguments])
    traced, result["traced"] = run(instrument, ["--check", *arguments], EXPANSION_TRACE=str(trace))
    for label, check in (("stock", stock_check), ("traced", traced)):
        if check.returncode:
            result[label]["diagnostic"] = (check.stdout + check.stderr).decode("utf-8", "replace")[:1200]
    paths = sorted(trace.glob("unit-*.tsv"))
    if paths:
        result["units"] = summarize(trace_units(paths))
        details = scratch.parent / "details"
        details.mkdir(exist_ok=True)
        archive_path = details / f"expansion-workload-{name}.tar.gz"
        with tarfile.open(archive_path, "w:gz") as archive:
            for path in paths:
                archive.add(path, arcname=f"{name}/{path.name}", recursive=False)
        result["trace_sha256"] = sha256(archive_path.read_bytes()).hexdigest()
    if stock_check.returncode or traced.returncode:
        return result

    result.update(products(scratch, stock, instrument, name, run, flags, arguments))
    return result


def read_times(path):
    stages = {}
    if path.exists():
        for line in path.read_text(encoding="utf-8").splitlines():
            stage, ns = line.split("\t")
            stages[stage] = stages.get(stage, 0) + int(ns)
    return stages


def run_fixture(scratch, stock, instrument, name):
    files, graph = FIXTURES[name]
    root = scratch / "fixtures" / name
    environment = dict(os.environ, LC_ALL="C")
    for key in ("EXPANSION_TRACE", "EXPANSION_TIMES"):
        environment.pop(key, None)
    if graph:
        shutil.copytree(HERE / "callback/common", root)
        shutil.copy(HERE / files, root / "relay" / "relay.wf")
        command = ["--graph", "modules.wfg", "--check-modules"]
    else:
        root.mkdir(parents=True)
        if name in CHAINS:
            (root / "chain.wf").write_bytes(chain_source(CHAINS[name]))
        else:
            for file in files:
                shutil.copy(HERE / file, root / Path(file).name)
            if name == "disjoint":
                path = root / "sources.wf"
                path.write_bytes(path.read_bytes().replace(b"one::<u8>", b"one::<u32>"))
        command = ["--check", *(Path(file).name for file in files)]

    def run(binary, arguments, **extra):
        done = subprocess.run(["taskset", "-c", environment["MEASURE_CORE"], binary, *arguments], cwd=root,
                              env=dict(environment, **extra), capture_output=True)
        return {"exit": done.returncode, "stdout": done.stdout.decode("utf-8", "replace"),
                "stderr": done.stderr.decode("utf-8", "replace")[-2000:]}

    started = time.monotonic_ns()
    stock_run = run(stock, command)
    stock_ns = time.monotonic_ns() - started
    trace = scratch / "traces" / name
    trace.mkdir(parents=True)
    started = time.monotonic_ns()
    traced = run(instrument, command, EXPANSION_TRACE=str(trace))
    result = {"stock_ns": stock_ns, "traced_ns": time.monotonic_ns() - started, "stock": stock_run, "instrument_exit": traced["exit"],
              "matching_output": stock_run == traced, "source": source_identity(root, sources_in(root))}
    if graph:
        result["entry"] = run(stock, ["--check", "--graph", "modules.wfg", "--entry", "small"])
    # A differing verdict or a stopped instrument is a result to deliver.
    # The oracles over the delivered rows refuse it.
    if (traced["exit"], traced["stdout"]) != (stock_run["exit"], stock_run["stdout"]):
        result["instrument_stderr"] = traced["stderr"]
        result["units"] = []
        return result
    result["units"] = trace_directory(trace)
    if not stock_run["exit"] and (not graph or not result["entry"]["exit"]):
        arguments = ["--graph", "modules.wfg", "--entry", "small"] if graph else command[1:]
        result.update(products(scratch, stock, instrument, name, runner(root), [], arguments))
    # Keep the raw rows beside the summary for later analysis.
    details = scratch.parent / "details"
    details.mkdir(exist_ok=True)
    result["files"] = {}
    for path in trace.glob("unit-*.tsv"):
        filename = f"expansion-trace-{name}.{path.stem.split('-')[1]}.tsv"
        shutil.copy(path, details / filename)
        result["files"][filename] = sha256(path.read_bytes()).hexdigest()
    return result


def deep_source(n, order):
    # One ordinary root, n binary steps, and no operand-directed call.
    parts = []
    for level in range(n + 1):
        calls = "" if level == n else "".join(
            f"  step{level + 1}::<{head}<T>>();\n" for head in order)
        parts.append(f"fn step{level}<T>() -> result: unit pure {{\n{calls}  return unit;\n}}\n")
    parts.append("""fn main() -> status: std::process::ExitStatus pure {
  step0::<u8>();
  return std::process::exit_status(code: 0_u8);
}
""")
    return "\n".join(parts).encode()


def early_controls(scratch, instrument):
    root = scratch / "early"
    root.mkdir()
    reports = []
    # Always run the tiny sentinel first. With an absent hook it finishes
    # normally and the missing stop prevents starting the larger inputs.
    for n in (2, 8, 32, 96):
        for order in (("Box", "Option"), ("Option", "Box")):
            source = deep_source(n, order)
            (root / "deep.wf").write_bytes(source)
            for limit in ("A", "B2", "C2", "B4", "C4", "B8", "C8"):
                if n == 2 and limit != "A":
                    continue
                done = subprocess.run(["taskset", "-c", os.environ["MEASURE_CORE"], instrument,
                                       "--check", "deep.wf"], cwd=root, capture_output=True,
                                      env=dict(os.environ, EXPANSION_TRACE=str(root), EXPANSION_EARLY=limit))
                expect("stop before inventory", done.returncode, 86)
                fields = done.stdout.decode().strip().split("\t")
                decision, target, *counts, paths = fields
                row = dict(n=n, first=order[0], limit=limit, decision=decision, target=target,
                           source=sha256(source).hexdigest(), paths=paths.split(";"))
                row.update(zip(("nodes", "distinct_keys", "expanded_keys", "expansions", "edges",
                                "attempts", "repeats", "new_terms", "pending", "eligible", "vectors", "ns"),
                               map(int, counts), strict=True))
                reports.append(row)
    expect("early inventory files", list(root.glob("unit-*.tsv")), [])
    check_early(reports)
    return reports


def check_early(reports):
    expected = {(n, first, limit) for n in (2, 8, 32, 96) for first in ("Box", "Option")
                for limit in (["A"] if n == 2 else ["A", "B2", "C2", "B4", "C4", "B8", "C8"])}
    same_members("early cases", {(r["n"], r["first"], r["limit"]) for r in reports}, expected)
    expect("early records", len(reports), len(expected))
    costs = {}
    for row in reports:
        order = ("Box", "Option") if row["first"] == "Box" else ("Option", "Box")
        source = deep_source(row["n"], order)
        expect("early source", row["source"], sha256(source).hexdigest())
        k = 1 if row["limit"] == "A" else int(row["limit"][1:])
        depth = k.bit_length()
        expect("early outcome", (row["decision"], row["target"]), ("excess", f"step{depth}"))
        expect("early allowance", (row["eligible"], row["vectors"]), (1, k + 1))
        paths = row["paths"]
        expect("early witness count", len(paths), k + 1)
        expect("early distinct paths", len(set(paths)), k + 1)
        for path in paths:
            sites = list(map(int, path.split(">")))
            expect("early witness length", len(sites), depth + 1)
            for i, offset in enumerate(sites):
                if not source[offset:].startswith(f"step{i}::<".encode()):
                    raise Mismatch("early witness site")
        # Work in the prefix is independent of the size of the remaining
        # binary tree. Parsing, graph extraction and eligibility read it once.
        prefix = [row[key] for key in ("distinct_keys", "expanded_keys", "expansions", "edges",
                                       "attempts", "repeats", "new_terms", "pending")]
        expect("early prefix", prefix, costs.setdefault(k, prefix))
        if not row["nodes"] or not row["ns"] or row["expanded_keys"] >= row["distinct_keys"]:
            raise Mismatch("early counters")


def check_kind_control(differences):
    # The observer took the wrong entry point. Every site and both keys
    # should still agree, so require complementary differences on kind.
    expect("kind control phases", sorted(differences), ["concrete", "preflight", "symbolic"])
    for phase, rows in differences.items():
        missing = sorted(row[2:] for row in rows if row[:2] == ["call", "missing"])
        extra = sorted(row[2:] for row in rows if row[:2] == ["operand", "extra"])
        expect(phase + " missing direct calls", len(missing), 5 if phase == "symbolic" else 3)
        expect(phase + " spurious operand requests", extra, missing)
        expect(phase + " changed only kind", len(rows), len(missing) * 2)


def probe_pilot(scratch, stock, instrument, module):
    early = early_controls(scratch, instrument)
    # A trace pass can allocate and compare sets. The separate timing
    # passes perform no graph extraction or serialization of requests.
    def emit(binary, **extra):
        environment = dict(os.environ, LC_ALL="C")
        for key in ("EXPANSION_TRACE", "EXPANSION_TIMES"):
            environment.pop(key, None)
        environment.update(extra)
        command = ["taskset", "-c", environment["MEASURE_CORE"], binary, "--emit-llvm", "pilot.wf"]
        started = time.monotonic_ns()
        result = subprocess.run(command, cwd=scratch / "source", env=environment,
                                stdout=subprocess.PIPE, check=True)
        elapsed = time.monotonic_ns() - started
        if result.stdout != module:
            raise Mismatch("different pilot LLVM bytes")
        return {"process_ns": elapsed, "exit": result.returncode,
                "sha256": sha256(result.stdout).hexdigest()}

    untouched = scratch / "stock-trace"
    untouched.mkdir()
    emit(stock, EXPANSION_TRACE=str(untouched))
    try:
        trace_directory(untouched)
    except Mismatch as error:
        expect("stock control", str(error), "missing compiler trace")
    else:
        raise Mismatch("stock compiler unexpectedly wrote a trace")
    damaged = scratch / "wrong-kind"
    damaged.mkdir()
    emit(instrument, EXPANSION_TRACE=str(damaged), EXPANSION_MISLABEL="yes")
    wrong, = trace_directory(damaged)
    kind_control = {phase: r["mismatches"] for phase, r in wrong["phases"].items()}
    check_kind_control(kind_control)
    path = scratch / "trace"
    path.mkdir()
    traced = emit(instrument, EXPANSION_TRACE=str(path))
    units = trace_directory(path)
    named = [unit for unit in units if "pilot.wf" in unit["label"].split(",")]
    unit = named[0] if len(named) == 1 else {"outcome": f"{len(named)} units", "phases": {}}
    trials = []
    for index, side in enumerate(("stock", "instrument", "instrument", "stock")):
        if side == "stock":
            row = emit(stock)
        else:
            timing = scratch / f"times-{index}.tsv"
            row = emit(instrument, EXPANSION_TIMES=str(timing))
            row["times_ns"] = read_times(timing)
        trials.append(dict(row, side=side))
    fixtures = {name: run_fixture(scratch, stock, instrument, name) for name in FIXTURES}
    programs = {}
    for name, root, arguments in workloads(scratch):
        try:
            programs[name] = run_workload(scratch, stock, instrument, name, root, arguments)
        except Exception as error:
            programs[name] = {"failure": type(error).__name__, "line": error.__traceback__.tb_lineno}
    summary = {name: dict(result, units=summarize(result["units"])) for name, result in fixtures.items()}
    record = {"stock_trace": "absent", "trace_sha256": traced["sha256"], "outcome": unit["outcome"],
              "phases": unit["phases"], "kind_control": kind_control,
              "trials": trials, "early": early, "fixtures": summary, "workloads": programs}
    # Preparation delivers the observations. Only the reader of the
    # downloaded files may count them as evidence.
    failures = []
    for name, compare in (
        ("pilot", lambda: check_probe(record, sha256(module).hexdigest())),
        ("fixtures", lambda: record.update(fixture_controls=list(fixture_controls(fixtures)))),
        ("programs", lambda: check_workloads(scratch.parent / "details", programs)),
    ):
        try:
            compare()
        except Exception as error:
            failures.append(f"{name}: {type(error).__name__}: {str(error)[:500]}")
    record["oracle"] = " | ".join(failures) or "pass"
    return record


def fixture_traces(directory, summary):
    # Rebuild each input's units from the delivered raw rows.
    results = {}
    for name, result in summary.items():
        paths = sorted(directory.glob(f"expansion-trace-{name}.*.tsv"), key=lambda path: int(path.name.split(".")[1]))
        expect(f"{name} files", {p.name: sha256(p.read_bytes()).hexdigest() for p in paths}, result["files"])
        units = trace_units(paths)
        expect(f"{name} summary", summarize(units), result["units"])
        results[name] = dict(result, units=units)
    return results


def check_products(name, program):
    native = program["native"]
    expect(f"{name} build", native["exit"], 0)
    if not 0 < native["text_bytes"] <= native["program_bytes"]:
        raise Mismatch(f"{name} text size")
    if name not in ENTRIES:
        expect(f"{name} execution", (native["status"], native["silent"]), (0, True))
    baseline, measured = (program["emit"][label] for label in ("stock", "instrument"))
    expect(f"{name} emission", baseline["exit"], 0)
    for field in ("exit", "llvm_bytes", "llvm_sha256", "definitions"):
        expect(f"{name} {field}", measured[field], baseline[field])
    if not baseline["llvm_bytes"] or not baseline["definitions"]:
        raise Mismatch(f"{name} empty LLVM")
    check_reading(measured["times_ns"], ("check", "lower", "emit"))


def check_lookups(name, reading):
    # Check the combinations written in the clients independently of both
    # walks. A change in an actual or capacity must survive the group expansion.
    terms = {i: node for i, *node in reading["nodes"]}
    names = {decl: target for _, decl, target, _ in reading["keys"]}
    def actual(i):
        tag, decl = terms[i]
        expect("lookup function", tag, "function")
        return names[decl]

    combinations = []
    for _, _, target, args in reading["keys"]:
        if target != "hash_map_lookup":
            continue
        _, _, hash_fn, equal, _, _, _, visitor, ceiling = args
        kind, ty, capacity = terms[ceiling]
        expect("lookup ceiling", (kind, ty), ("value", "Integer(U64)"))
        combinations.append((actual(hash_fn), actual(equal), actual(visitor), capacity))
    if name == "hash-map":
        expected = [
            (f"hash_map_test_{h}_hash", f"hash_map_test_{eq}_equal", f"hash_map_test_{v}_read", n)
            for h, eq, v, n in [
                ("scalar", "scalar", "scalar", 8), ("last", "scalar", "scalar", 8),
                ("identity", "scalar", "scalar", 64), ("identity", "scalar", "scalar", 48),
                ("identity", "scalar", "scalar", 2097152), ("cycle", "scalar", "scalar", 3),
                ("owned", "owned", "owned_shrink", 64), ("owned", "owned", "owned", 2),
                ("unit", "unit", "unit", 3),
            ]
        ]
    else:
        expected = [("record_id_hash", "record_id_equal", "record_read_handle", n) for n in (0, 2, 8)]
    expect(name + " lookup combinations", sorted(combinations), sorted(expected))


def check_workloads(directory, programs, *, historical=False):
    rewrites = rewrite_inputs()
    same_members("programs", set(programs), set(BUNDLES) | set(ENTRIES) | set(rewrites))
    for name, program in programs.items():
        if "failure" in program:
            raise Mismatch(f"{name} failed: {program}")
        check_products(name, program)
        if name not in ENTRIES:
            if name in BUNDLES:
                expect(name, program["arguments"], BUNDLES[name])
                expect(f"{name} source", program["source"], source_identity(CONTAINERS, BUNDLES[name]))
            else:
                expect(name, program["arguments"], list(rewrites[name]))
                expect(f"{name} source", program["source"], identify(rewrites[name]))
        else:
            pin, graph, entry, _ = ENTRIES[name]
            expect(f"{name} version", program["pin"], pins()[pin])
            expect(name, program["arguments"], ["--graph", graph, "--entry", entry])
            if program["source"]["records"] < 1 or len(program["source"]["sha256"]) != 64:
                raise Mismatch(f"{name} source identity")
        expect(f"{name} stock check", program["stock"]["exit"], 0)
        for field in ("exit", "stdout_sha256", "stderr_sha256"):
            expect(f"{name} check {field}", program["stock"][field], program["traced"][field])
        path = directory / f"expansion-workload-{name}.tar.gz"
        expect(f"{name} trace", sha256(path.read_bytes()).hexdigest(), program["trace_sha256"])
        # Read only the expected regular members. Unit ordinals are
        # per-process IDs, independent of concurrent completion order.
        with tarfile.open(path, "r:gz") as archive, TemporaryDirectory() as scratch:
            members = archive.getmembers()
            expected = sorted(f"{name}/unit-{i}.tsv" for i in range(len(program["units"])))
            expect(f"{name} unit files", [m.name for m in members], expected)
            paths = []
            for index, member in enumerate(members):
                if not member.isfile():
                    raise Mismatch(f"{name} non-file unit")
                unit_path = Path(scratch) / str(index)
                unit_path.write_bytes(archive.extractfile(member).read())
                paths.append(unit_path)
            units = trace_units(paths)
        expect(f"{name} summary", summarize(units), program["units"])
        if not units:
            raise Mismatch(f"{name} missing units")
        for unit in units:
            expect(f"{name} unit", unit["outcome"], "accept")
            same_members("workload phases", set(unit["phases"]), {"preflight", "concrete", "symbolic"})
            check_prefix(unit["phases"]["symbolic"])
            for phase, reading in unit["phases"].items():
                try:
                    check_panel(reading)
                    if not historical:
                        check_request_rows(reading)
                except Mismatch as error:
                    raise Mismatch(f"{name} {unit['label'].split(',')[0]} {phase}: {error}") from error
        if name.startswith("window"):
            reading = concrete_unit(units, "windows.wf")["phases"]["concrete"]
            expect(name + " minimum", reading["limits"]["all"]["B"], 1 if name == "window-closed" else 2)
            if name in ("window", "window-unrelated"):
                for phase in ("concrete", "symbolic"):
                    view = units[0]["phases"][phase]
                    calls = [(kind, callee) for kind, _, caller, callee, *_ in view["edges"] if caller == "pair"]
                    expect(name + " request kinds " + phase, sorted(calls),
                           sorted([("call", "slots_new"), ("operand", "free_empty")] *
                                  (4 if phase == "symbolic" else 2)))
                    pooled = view["walks"]["C(1)"]
                    expect(name + " pooled " + phase, pooled["outcome"],
                           "excess" if name == "window" else "complete")
        if name in ("indexed-membership", "trace-closed", "stores-closed", "hash-map"):
            check_lookups(name, units[0]["phases"]["concrete"])
        if name == "indexed-membership":
            reading = concrete_unit(units, "indexed-store.wf")["phases"]["concrete"]
            lookups = {site for kind, site, _, callee, *_ in reading["edges"]
                       if kind == "call" and callee == "hash_map_lookup"}
            expect("indexed lookup sites", len({site for site, _, _, file, _ in reading["sites"]
                                                  if file == "indexed-store.wf" and site in lookups}), 3)


def verify_slice(directory, identity, *, downloaded):
    files = {p.name: p.read_bytes() for p in directory.glob("expansion-*.jsonl")}
    timing_csv = (directory / "measurement.csv").read_text(encoding="utf-8") if downloaded else None
    records = read_records(files, identity, timing_csv)
    check_pilot(records, downloaded)
    if identity["piece"] == PROBE and downloaded:
        probe = records["candidate", "pilot"]["probe"]
        # Only this retained, pre-multiplicity slice lacks the second
        # relation. Never infer the format from the absence of a record.
        historical = (identity["run"], identity["candidate"]) == (
            "50558391115", "730ac6c44e341462e82e1a74bf98ec97fc8da688")
        if not historical:
            check_kind_control(probe["kind_control"])
        for phase, reading in probe["phases"].items():
            check_pilot_support(phase, reading)
            check_panel(reading)
            if not historical:
                check_request_rows(reading)
        check_early(probe["early"])
        fixtures = fixture_traces(directory, probe["fixtures"])
        controls = list(fixture_controls(fixtures))
        expect("fixture controls", probe["fixture_controls"], controls)
        if not historical:
            for fixture in fixtures.values():
                for unit in fixture["units"]:
                    for reading in unit["phases"].values():
                        if not reading["errors"]:
                            check_request_rows(reading)
        check_workloads(directory, probe["workloads"], historical=historical)


def negative_controls():
    # A wrong reading must fail at the intended comparison. Each mutation
    # starts over so that an earlier failed comparison cannot hide another.
    mutations = [
        ("request: missing", ("requests",), control()["requests"][:1]),
        ("request: extra", ("requests",), control()["requests"] + [
            ("concrete", "f<u8>", "third", "call", "g", "Right<u8>")]),
        ("eligible", ("pair", "eligible"), ["s", "t", "unrelated"]),
        ("origins", ("pair", "arrivals"), {"s": ["x", "y"], "closed-late": ["x"]}),
        ("vectors at s", ("pair", "arrivals", "s"), ["x"]),
        ("union", ("pair", "union"), ["x", "y", "z"]),
        ("B", ("pair", "B"), 1),
        ("C", ("pair", "C"), 2),
        ("distinct witness", ("pair", "B1", "witness"), ["x", "x"]),
        ("pending", ("pair", "C1", "pending"), 1),
        ("component", ("callback", "component"), False),
        ("caller", ("callback", "caller"), "reject"),
        ("execution", ("callback", "execution"), True),
        ("step keys", ("steps",), 3),
        ("shared child", ("shared_terms",), 2),
        ("terminal", ("terminal",), "accept"),
        ("absent proof_roots", ("proof_roots",), None),
    ]
    for label, path, value in mutations:
        row = control()
        record = row
        for field in path[:-1]:
            record = record[field]
        if value is None:
            del record[path[-1]]
        else:
            record[path[-1]] = value
        try:
            check_control(row)
        except Mismatch as error:
            if not str(error).startswith(label):
                raise
            yield str(error)
        else:
            raise Mismatch(f"missed control {label}")


def delivery_controls():
    # Reuse the first successful timing CSV. Its missing details are
    # represented by synthetic headers here, never by measured values.
    identity = slice_identity("example", "reference", "trial", 1, 6)
    headers = {}
    for side in SIDES:
        fields = dict(identity, side=side, phase="prepare",
                      compiler="trial" if side == "candidate" else "reference")
        headers[f"expansion-{side}.jsonl"] = "".join(
            json.dumps(dict(fields, kind=kind)) + "\n" for kind in ("self-test", "pilot"))
    read_records(headers, identity)
    name = "expansion-twin.jsonl"
    first, last = headers[name].splitlines(keepends=True)
    for label, replacement in (
        ("missing file", None), ("records: missing", first), ("duplicate record", first + first + last),
        ("invalid JSON", first + last[:-2]), ("side", headers["expansion-base.jsonl"]),
        ("preparation record", first + json.dumps(dict(json.loads(last), round=1))),
        ("run", first + json.dumps(dict(json.loads(last), run="other"))),
        ("compiler", first + json.dumps(dict(json.loads(last), compiler="trial"))),
        ("sha256", first + json.dumps(dict(json.loads(last), sha256="other"))),
    ):
        changed = headers.copy()
        if replacement is None:
            del changed[name]
        else:
            changed[name] = replacement
        try:
            read_records(changed, identity)
        except Mismatch as error:
            if not str(error).startswith(label):
                raise
            yield str(error)
        else:
            raise Mismatch(f"missed delivery control {label}")

    data = (HERE / "pilot-wall.csv").read_text(encoding="utf-8")
    check_csv(data, identity)
    lines = data.splitlines(keepends=True)
    for label, changed in (("timings: missing", "".join(lines[:-1])),
                           ("duplicate timing", data + lines[-1]),
                           ("timings: missing", data.replace(PIECE, "other", 1))):
        try:
            check_csv(changed, identity)
        except Mismatch as error:
            if not str(error).startswith(label):
                raise
            yield str(error)
        else:
            raise Mismatch(f"missed timing control {label}")

    # A different slice can have exactly the same sides, rounds and piece.
    # Build matching detail rows, then change one reading at a time.
    try:
        read_records(headers, identity, data)
    except Mismatch as error:
        if not str(error).startswith("checks: missing"):
            raise
        yield str(error)
    else:
        raise Mismatch("accepted timing CSV with preparation records alone")
    timed = headers.copy()
    for row in csv.DictReader(io.StringIO(data)):
        side = row["side"]
        filename = f"expansion-{side}.jsonl"
        item = dict(identity, side=side, phase="time", kind="check",
                    compiler="trial" if side == "candidate" else "reference",
                    round=int(row["round"]), wall=float(row["wall"]), exit=0)
        timed[filename] += json.dumps(item) + "\n"
    prefix, sample = timed[name].rstrip().rsplit("\n", 1)
    for label, replacement in (
        ("checks: missing", ""),
        ("duplicate check", sample + "\n" + sample),
        ("check round", json.dumps(dict(json.loads(sample), round=0))),
        ("check exit", json.dumps(dict(json.loads(sample), exit=1))),
        ("check wall", json.dumps(dict(json.loads(sample), wall=1.0))),
    ):
        changed = timed.copy()
        changed[name] = prefix + "\n" + replacement
        try:
            read_records(changed, identity, data)
        except Mismatch as error:
            if not str(error).startswith(label):
                raise
            yield str(error)
        else:
            raise Mismatch(f"missed timed record control {label}")
    read_records(timed, identity, data)


REFUSAL_FIELDS = ("distinct_keys", "expanded_keys", "expansions", "attempts", "edges",
                  "repeats", "new_terms", "pending", "target", "vectors")


def check_refusals(refusals):
    same_members("refusal controls", set(refusals), {"A", "B(1)", "C(1)"})
    for limit, work in refusals.items():
        # One seed and two resolved children, with one child queued at refusal.
        expect(f"first refusal {limit}", work, dict(distinct_keys=3, expanded_keys=1,
               expansions=1, attempts=3, edges=2, repeats=0, new_terms=2, pending=1,
               target=1, vectors=2))


def check_families(report):
    expected = []
    for n in range(1, 7):
        expected.extend((dict(family="chain", n=n, B=2 ** n, C=2 ** n, keys=2 ** (n + 1) - 1),
                         dict(family="fan", n=n, B=n, C=n, keys=n + 2),
                         dict(family="fan-beside-origins", n=n, B=n, C=1, keys=2 * n + 3)))
    order = lambda row: (row["family"], row["n"])
    expect("family rows", sorted(report["families"], key=order), sorted(expected, key=order))
    expect("unrelated rows", report["unrelated"], [
        dict(with_other=other, limit=limit, outcome="excess" if refused else "complete")
        for other in (False, True) for limit, refused in (("A", True), ("B(2)", False), ("C(1)", not other))
    ])


def model_tests():
    # Run the candidate's standalone graph tests once per slice, in
    # preparation of the first side. The stock compiler is independent.
    binary = Path(os.environ["MEASURE_SCRATCH"]) / "expansion-controls"
    wrapper = ["perl", ".github/run-check.pl"]
    subprocess.run([*wrapper, "expansion-controls-build", "rustc", "--edition=2024", "--test",
                    "-O", "-C", "debug-assertions=yes", "-C", "overflow-checks=yes",
                    str(HERE / "controls.rs"), "-o", str(binary)], check=True)
    result = subprocess.run([*wrapper, "expansion-controls", "taskset", "-c", os.environ["MEASURE_CORE"],
                             str(binary), "--test-threads=1", "--format=pretty", "--color=never",
                             "--show-output"],
                            stdout=subprocess.PIPE, text=True)
    if result.returncode:
        print(result.stdout, file=sys.stderr)
        result.check_returncode()
    passed = [line.split()[1] for line in result.stdout.splitlines()
              if line.startswith("test ") and line.endswith(" ... ok")]
    expect("model tests", sorted(passed), sorted(MODEL_TESTS))
    refusals, families, unrelated = {}, [], []
    for line in result.stdout.splitlines():
        if line.startswith("family\t"):
            _, name, n, b, c, keys = line.split("\t")
            families.append({"family": name, "n": int(n), "B": int(b), "C": int(c), "keys": int(keys)})
        elif line.startswith("unrelated\t"):
            _, other, limit, outcome = line.split("\t")
            unrelated.append({"with_other": other == "true", "limit": limit, "outcome": outcome})
        elif line.startswith("refusal\t"):
            _, limit, *counts = line.split("\t")
            if limit in refusals:
                raise Mismatch(f"duplicate refusal {limit}")
            refusals[limit] = dict(zip(REFUSAL_FIELDS, map(int, counts), strict=True))
    check_refusals(refusals)
    check_families(dict(unrelated=unrelated, families=families))
    return sorted(passed), refusals, families, unrelated


def self_test():
    # Each bad input must still fail for its own reason. A valid input must
    # also pass, so rejecting every reading cannot satisfy this test.
    detected = list(negative_controls())
    check_control(control())
    report = {"test": "pass", "detected": detected, "delivery": list(delivery_controls())}
    if os.environ["MEASURE_PIECES"] == PROBE:
        report["probe_controls"] = list(probe_controls())
    if os.environ["MEASURE_SIDE"] == "base":
        report["model"], report["refusals"], report["families"], report["unrelated"] = model_tests()
    return report


def pilot(scratch, compiler):
    source = (scratch / "source" / "pilot.wf").read_bytes()
    verdict = (scratch / ("verdict-" + os.environ["MEASURE_PIECES"])).read_text()
    emitted = subprocess.run(
        ["taskset", "-c", os.environ["MEASURE_CORE"], compiler, "--emit-llvm", "pilot.wf"],
        cwd=scratch / "source", stdout=subprocess.PIPE, check=True,
    )
    module = emitted.stdout
    # Count public entries as in backend/tests/generics.rs. These are
    # emission observations only, independent of body and proof counts.
    entries = [line.split(b"@", 1)[1].split(b"(", 1)[0].strip(b'"')
               for line in module.splitlines() if line.startswith(b"define ")]
    definitions = {
        name: sum(symbol.startswith(f"wf_{name}$instance$".encode())
                  and not symbol.endswith(b".body") for symbol in entries)
        for name in ("fork", "leaf")
    }
    reading = {
        "input": "pilot.wf", "bytes": len(source), "sha256": sha256(source).hexdigest(),
        "verdict": verdict, "llvm_bytes": len(module), "llvm_sha256": sha256(module).hexdigest(),
        "definitions": definitions, "emit_exit": emitted.returncode,
        "rustc": subprocess.check_output(["rustc", "-V"], text=True).strip(),
        "profile": "gate", "core": os.environ["MEASURE_CORE"], "cache": False,
    }
    if os.environ["MEASURE_PIECES"] == PROBE and os.environ["MEASURE_SIDE"] == "candidate":
        reading["probe"] = probe_pilot(scratch, compiler, os.environ["EXPANSION_COMPILER"], module)
    return reading


def publish(kind, row):
    # Only these selected records are public. Leave working files and
    # diagnostic streams in the side's private scratch directory.
    scratch = Path(os.environ["MEASURE_SCRATCH"])
    side = os.environ["MEASURE_SIDE"]
    details = scratch.parent / "details"
    details.mkdir(exist_ok=True)
    record = current_slice()
    record.update(kind=kind, side=side, phase=os.environ["MEASURE_PHASE"],
                  compiler=subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip(),
                  candidate=subprocess.check_output(["git", "-C", os.environ["MEASURE_CANDIDATE"],
                                                     "rev-parse", "HEAD"], text=True).strip(),
                  sha256=sha256((scratch / "source" / "pilot.wf").read_bytes()).hexdigest())
    record.update(row)
    with (details / f"expansion-{side}.jsonl").open("a", encoding="utf-8") as output:
        output.write(json.dumps(record, separators=(",", ":")) + "\n")


if __name__ == "__main__":
    if sys.argv[1:] == ["self-test"]:
        publish("self-test", self_test())
    elif len(sys.argv) == 3 and sys.argv[1] == "pilot":
        publish("pilot", pilot(Path(os.environ["MEASURE_SCRATCH"]), sys.argv[2]))
    elif sys.argv[1:] == ["check-preparation"]:
        verify_slice(Path(os.environ["MEASURE_SCRATCH"]).parent / "details",
                     current_slice(), downloaded=False)
    elif len(sys.argv) in (8, 9) and sys.argv[1] == "check-download":
        verify_slice(Path(sys.argv[2]), slice_identity(*sys.argv[3:]), downloaded=True)
    else:
        raise SystemExit("usage: evidence.py self-test | pilot COMPILER | check-preparation"
                         " | check-download DIR RUN BASE CANDIDATE FIRST ROUNDS [PIECE]")
