"""Damage one part of the downloaded evidence at a time in CI scratch.

Usage: download_controls.py DIR [requests]. With `requests`, the slice
carries per-request event counts, and the general request check is also
exercised on the delivered hash map trace.
"""

from copy import deepcopy
import json
from pathlib import Path
import runpy
import sys
import tarfile
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
reader = runpy.run_path(str(HERE / "evidence.py"))
directory = Path(sys.argv[1])
if sys.argv[2:] not in ([], ["requests"]):
    raise SystemExit("usage: download_controls.py DIR [requests]")
candidate = directory / "expansion-candidate.jsonl"
original = candidate.read_bytes()
rows = [json.loads(line) for line in original.splitlines()]
pilot, = [row for row in rows if row["kind"] == "pilot"]
identity = reader["slice_identity"](*(pilot[k] for k in ("run", "base", "candidate", "first", "rounds", "piece")))
failures = []


def damage(label, phase, change, diagnostic):
    changed = deepcopy(rows)
    record, = [row for row in changed if row["kind"] == "pilot"]
    change(record["probe"]["phases"][phase])
    candidate.write_text("".join(json.dumps(row) + "\n" for row in changed), encoding="utf-8")
    try:
        reader["verify_slice"](directory, identity, downloaded=True)
    except reader["Mismatch"] as error:
        if not str(error).startswith(diagnostic):
            raise
        print(label, error)
    else:
        failures.append(label)
    finally:
        candidate.write_bytes(original)


def closed_nominal_beside_field(reading):
    # A closed request whose destination a reused field also names leaves
    # the origins and the call relation unchanged when it is lost.
    closed = {site for site, _, is_closed, *_ in reading["sites"] if is_closed}
    reused = {edge[5] for edge in reading["edges"] if edge[0] == "cached-field"}
    return [edge for edge in reading["edges"] if edge[0] == "nominal" and edge[1] in closed and edge[5] in reused]


def drop_closed_nominal(reading):
    edge, = [e for e in closed_nominal_beside_field(reading) if e[2:4] == ["cancel_state", "SharedRead"]]
    reading["edges"].remove(edge)


damage("lost closed nominal", "concrete", drop_closed_nominal, "request coverage")
damage("zero observed work", "concrete", lambda r: r.update(requests=0), "request count")
damage("extra preflight work", "preflight", lambda r: r.update(requests=r["requests"] + 1), "request count")


def hash_map_concrete():
    # The delivered archive's digest already guards its bytes. Damage the
    # parsed reading so that only the comparison of observed requests with
    # the written graph's identities and event counts can notice.
    program = pilot["probe"]["workloads"]["hash-map"]
    path = directory / "expansion-workload-hash-map.tar.gz"
    with tarfile.open(path, "r:gz") as archive, TemporaryDirectory() as scratch:
        member, = archive.getmembers()
        unit_path = Path(scratch) / "unit"
        unit_path.write_bytes(archive.extractfile(member).read())
        unit, = reader["trace_units"]([unit_path])
    reader["expect"]("hash map units", len(program["units"]), 1)
    return unit["phases"]["concrete"]


def request_damage(label, reading, change, diagnostic):
    changed = deepcopy(reading)
    change(changed)
    try:
        reader["check_request_rows"](changed)
    except reader["Mismatch"] as error:
        if not str(error).startswith(diagnostic):
            raise
        print(label, error)
    else:
        failures.append(label)


if sys.argv[2:] == ["requests"]:
    reading = hash_map_concrete()
    reader["check_request_rows"](reading)
    lost = closed_nominal_beside_field(reading)
    reader["expect"]("closed nominal beside a reused field", len(lost) > 0, True)
    request_damage("hash map lost closed nominal", reading, lambda r: r["edges"].remove(lost[0]),
                   "request coverage")
    request_damage("hash map zero observed work", reading, lambda r: r.update(requests=0), "request count")

    def relabel_call(r):
        # Keep the site, both keys and the event count; change the kind only.
        edge = next(e for e in r["edges"] if e[0] == "call")
        edge[0] = "operand"

    request_damage("hash map call observed as operand", reading, relabel_call, "request coverage: missing ('call'")

# The report's size table describes the original measurement. Every cell,
# including the digest between definitions and native text, must line up.
table = (HERE / "COMPARISON.md").read_text().split("| Program | Source bytes |", 1)[1].split("\n\n", 1)[0]
programs = pilot["probe"]["workloads"]
seen = []
for line in table.splitlines()[2:]:
    cells = [cell.strip() for cell in line.strip("|").split("|")]
    name = cells[0]
    seen.append(name)
    program = programs[name]
    unit = max(program["units"], key=lambda u: u["files"])
    phase = unit["phases"]["concrete"]
    source, emit, native = program["source"], program["emit"]["stock"], program["native"]
    expected = [name, source["bytes"], source["sha256"][:12], phase["syntax_nodes"], phase["written_calls"],
                emit["llvm_bytes"], emit["definitions"], emit["llvm_sha256"][:12],
                native["text_bytes"], native["program_bytes"]]
    if cells != list(map(str, expected)):
        failures.append(f"{name} report cells {cells} differ from {expected}")
reader["expect"]("report rows", sorted(seen), sorted(programs))
if failures:
    raise SystemExit("missed controls: " + ", ".join(failures))
