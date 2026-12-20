"""Damage one part of the downloaded evidence at a time in CI scratch."""

from copy import deepcopy
import json
from pathlib import Path
import runpy
import sys


HERE = Path(__file__).resolve().parent
reader = runpy.run_path(str(HERE / "evidence.py"))
directory = Path(sys.argv[1])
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


def drop_closed_nominal(reading):
    edge, = [e for e in reading["edges"] if e[0] == "nominal" and e[2:4] == ["cancel_state", "SharedRead"]]
    reading["edges"].remove(edge)


damage("lost closed nominal", "concrete", drop_closed_nominal, "request coverage")
damage("zero observed work", "concrete", lambda r: r.update(requests=0), "request count")
damage("extra preflight work", "preflight", lambda r: r.update(requests=r["requests"] + 1), "request count")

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
