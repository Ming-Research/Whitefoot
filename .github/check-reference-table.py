#!/usr/bin/env python3
"""Hold tests/conformance/reference-table.jsonl to the draft and to the cases.

The table says which conformance case covers each way an event can end a
reference [REF-2]; its head comment states what it divides the events by and
defines its lines. This check names every construct, type form, column value and
writing prelude function of the draft that the table does not place, every cell
without a case, and every named case whose verdict is not what its cell promises.
It is Python because it compares text with text: the draft, the manifest, the
verdict ledger and the table. It runs no compiler. The draft's tables and the
ledger are read by check-spec-next.py's own functions.

`--self-test` requires the check to pass on the repository and to fail, naming
the fault, on each fault it protects against.
"""

from pathlib import Path
import importlib.util
import json
import re
import sys

ROOT = Path(__file__).resolve().parent.parent
sys.dont_write_bytecode = True
_spec = importlib.util.spec_from_file_location("check_spec_next", ROOT / ".github/check-spec-next.py")
draft = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(draft)

TABLE = Path("tests/conformance/reference-table.jsonl")
# The specification the table is held to, the draft until it becomes the active one.
CORE, APPENDIX = draft.CORE, draft.APPENDIX
COLUMNS = ("Parts", "Subscript", "Reference origin")
# What the draft lists, by the name of the table's lines that place it.
PLACED = {"construct": "construct row", "type": "type form", "value": "column value",
          "prelude": "writing prelude function"}
AXES = {
    "shape": {"shape", "holds", "spellings", "events"},
    "steps": {"steps"},
    "order": {"order", "uses"},
    "forms": {"forms", "of"},
}
RULE = "REF-2"


def plain(cell):
    return cell.replace("`", "").strip()


def draft_items(core, appendix):
    """What the draft lists that the table must place: {(kind, name)}."""
    items, tables = set(), draft.tables_of(core) + draft.tables_of(appendix)
    for header, rows in tables:
        if header[0] == "Construct":
            keys = [draft.SPAN.findall(cells[0])[0] for _, cells in rows]
            # A form with several rows is named by the whole cell, which says what selects each.
            items |= {("construct", key if keys.count(key) == 1 else plain(cells[0]))
                      for key, (_, cells) in zip(keys, rows)}
        elif header == draft.PROPERTY_HEADER:
            parts = header.index("Parts")
            items |= {("type", plain(cells[0])) for _, cells in rows if cells[parts] != "none"}
        elif header == draft.VALUES_HEADER:
            items |= {("value", f"{column}: {plain(cells[1])}") for _, cells in rows for column in COLUMNS
                      if cells[0].split(" (")[0] == column}
    for fence in draft.numbered_fences(draft.numbered_parts(appendix).get(draft.PRELUDE, [])):
        items |= {("prelude", name) for name in re.findall(r"^fn (\w+)\b.*\bwrites\(", fence, re.M)}
    return items


def required_cells(lines):
    """Every cell the table's axes ask for."""
    cells = set()
    for line in lines:
        if "shape" in line:
            cells |= {f"path/{line['shape']}/{event}/{by}/{to}" for event in line["events"]
                      for by in line["spellings"] for to in line["spellings"]}
        elif "steps" in line:
            cells |= {f"step/{step}/{event}/{side}" for step, events in line["steps"].items()
                      for event in events for side in ("above", "below")}
        elif "order" in line:
            cells |= {f"order/{row}/{use}" for row in line["order"] for use in line["uses"]}
        elif "forms" in line:
            cells |= {f"{line['of']}/{form}" for form in line["forms"]}
    return cells


def said(value):
    return isinstance(value, str) and bool(value.strip())


def case_errors(name, case, wanted, manifest, ledger):
    """Whether a named case's verdict, in both places it is stated, is the promised one:
    the rule `wanted`, or acceptance for None."""
    if case not in manifest and case not in ledger:
        return [f"{name}: names the case {case}, which neither the manifest nor the ledger holds"]
    errors = []
    stated = [("manifest", manifest[case].get("expect"))] if case in manifest else []
    if case in ledger:
        stated.append(("ledger", ledger[case][1].get("target")))
    for where, verdict in stated:
        verdict = verdict or {"kind": "none: the entry is removed"}
        if wanted is None:
            right = verdict["kind"] in ("accept", "run")
        else:
            right = verdict["kind"] == "reject" and verdict.get("rule") == wanted
        if not right:
            errors.append(f"{name}: the {where} gives {case} the verdict {verdict.get('rule') or verdict['kind']}, "
                          f"and the cell promises {wanted or 'acceptance'}")
    return errors


def cell_errors(line, manifest, ledger):
    name, fields = line["cell"], set(line) - {"cell"}
    if fields == {"cannot"}:
        return [] if said(line["cannot"]) else [f"{name}: gives no reason why no program can be written"]
    if fields - {"rule", "why"} != {"refuse", "accept"} or ("rule" in fields) != ("why" in fields):
        return [f"{name}: needs `refuse` and `accept`, with `rule` and `why` where another rule refuses first, "
                "or `cannot` alone"]
    if "why" in fields and not said(line["why"]):
        return [f"{name}: gives no reason why another rule refuses first"]
    errors = [f"{name}: names no case it {'refuses' if side == 'refuse' else 'accepts'}"
              for side in ("refuse", "accept") if not line[side]]
    for case in line["refuse"]:
        errors += case_errors(name, case, line.get("rule", RULE), manifest, ledger)
    for case in line["accept"]:
        errors += case_errors(name, case, None, manifest, ledger)
    return errors


def table_errors(core, appendix, lines, manifest, ledger):
    """Every fault of the table's `lines` against the draft, the manifest and the ledger."""
    errors, placed, cells = [], {}, {}
    for line in lines:
        if any(axis in line for axis in AXES):
            axis = next(axis for axis in AXES if axis in line)
            if set(line) != AXES[axis]:
                errors.append(f"the {axis} line's fields must be {', '.join(sorted(AXES[axis]))}")
                return errors
    required = required_cells(lines)
    for line in lines:
        kind = next((kind for kind in PLACED if kind in line), None)
        if kind:
            item = (kind, line[kind])
            if item in placed:
                errors.append(f"{PLACED[kind]} '{line[kind]}' has two lines")
            placed[item] = line
            if set(line) == {kind, "none"}:
                if not said(line["none"]):
                    errors.append(f"{PLACED[kind]} '{line[kind]}' is placed nowhere without a reason")
            elif set(line) == {kind, "in"} and line["in"]:
                errors += [f"{PLACED[kind]} '{line[kind]}' names {place}, which is no cell of the table"
                           for place in line["in"]
                           if place not in required and not any(cell.startswith(place + "/") for cell in required)]
            else:
                errors.append(f"{PLACED[kind]} '{line[kind]}' needs `in` with the cells it belongs to or `none`")
        elif "cell" in line:
            if line["cell"] in cells:
                errors.append(f"{line['cell']}: has two lines")
            cells[line["cell"]] = line
            errors += cell_errors(line, manifest, ledger)
        elif "open" in line:
            if set(line) != {"open", "judged", "why"} or not said(line["open"]) or not said(line["why"]):
                errors.append("an open line needs `open`, `judged` and `why`")
            else:
                errors += [f"open line: neither the manifest nor the ledger holds {case}" for case in line["judged"]
                           if case not in manifest and case not in ledger]
        elif not any(axis in line for axis in AXES):
            errors.append(f"a line of no known kind: {json.dumps(line)[:80]}")
    items = draft_items(core, appendix)
    errors += [f"{CORE}: the {PLACED[kind]} '{name}' has no line in {TABLE}"
               for kind, name in sorted(items - set(placed))]
    errors += [f"{TABLE}: the draft has no {PLACED[kind]} '{name}'" for kind, name in sorted(set(placed) - items)]
    errors += [f"{TABLE}: no line for the cell {cell}" for cell in sorted(required - set(cells))]
    errors += [f"{TABLE}: the cell {cell} is on no axis" for cell in sorted(set(cells) - required)]
    return errors


def read():
    lines = [json.loads(line) for line in (ROOT / TABLE).read_text().splitlines()
             if line.strip() and not line.startswith("#")]
    cases, _ = draft.load_manifest(ROOT / draft.MANIFEST)
    ledger, faults = draft.read_ledger(ROOT)
    if faults:
        raise SystemExit("reference-table: the verdict ledger does not read; see make spec-next")
    return ((ROOT / CORE).read_text(), (ROOT / APPENDIX).read_text(), lines,
            {case["id"]: case for case in cases}, ledger)


def self_test():
    core, appendix, lines, manifest, ledger = read()

    def row_after(text, header, change):
        """`text` with a copy of the first row of the table under `header`, its cells changed."""
        at = text.index("\n", text.index("\n| ---", text.index("\n" + header)) + 1) + 1
        cells = change(draft.table_cells(text[at:text.index("\n", at)]))
        return text[:at] + "| " + " | ".join(cells) + " |\n" + text[at:]

    def with_cells(change):
        return [change(dict(line)) if "cell" in line else line for line in lines]

    first = next(line for line in lines if line.get("refuse"))
    accepted = next(line["accept"][0] for line in lines if line.get("accept"))
    impossible = next(line for line in lines if "cannot" in line)["cell"]
    parts = "Parts: elements owned"
    typed = "| " + " | ".join(draft.PROPERTY_HEADER) + " |"
    header = draft.VALUES_HEADER
    faults = [
        ("a new construct row", "construct row 'probe_stmt' has no line",
         (row_after(core, "| Construct |", lambda cells: ["`probe_stmt`"] + cells[1:]), appendix, lines)),
        ("a new type form with values the table has", "type form 'Heap<T>' has no line",
         (row_after(core, typed, lambda cells: ["`Heap<T>`", parts.split(": ")[1]] + cells[2:]), appendix, lines)),
        ("a new reference origin", "column value 'Reference origin: chunk' has no line",
         (row_after(core, "| " + " | ".join(header) + " |", lambda _: ["Reference origin", "`chunk`", "A test."]),
          appendix, lines)),
        ("a new writing prelude function", "writing prelude function 'rotate' has no line",
         (core, appendix.replace("\nfn take_back<", "\nfn rotate<W>(window: &W) -> result: unit writes(window);"
                                 "\nfn take_back<", 1), lines)),
        ("a removed cell", f"no line for the cell {first['cell']}",
         (core, appendix, [line for line in lines if line is not first])),
        ("a refused case that is accepted", f"{first['cell']}: the manifest gives {accepted}",
         (core, appendix, with_cells(lambda line: line | {"refuse": [accepted]}
                                     if line["cell"] == first["cell"] else line))),
        ("a case that does not exist", f"{first['cell']}: names the case no-such-case",
         (core, appendix, with_cells(lambda line: line | {"accept": ["no-such-case"]}
                                     if line["cell"] == first["cell"] else line))),
        ("an empty reason", f"{impossible}: gives no reason",
         (core, appendix, with_cells(lambda line: line | {"cannot": " "} if line["cell"] == impossible else line))),
    ]
    failures = [f"the table fails as it is: {error}" for error in table_errors(core, appendix, lines, manifest, ledger)]
    for fault, message, (new_core, new_appendix, new_lines) in faults:
        errors = table_errors(new_core, new_appendix, new_lines, manifest, ledger)
        if not any(message in error for error in errors):
            failures.append(f"{fault}: expected a failure naming '{message}', got {errors[:3]}")
    for failure in failures:
        print(f"reference-table self-test: {failure}", file=sys.stderr)
    if failures:
        raise SystemExit(1)
    print(f"reference-table self-test: {len(faults)} faults found")


def main():
    if sys.argv[1:] == ["--self-test"]:
        self_test()
        return
    if sys.argv[1:]:
        raise SystemExit("usage: check-reference-table.py [--self-test]")
    core, appendix, lines, manifest, ledger = read()
    errors = table_errors(core, appendix, lines, manifest, ledger)
    for error in errors:
        print(f"reference-table: {error}", file=sys.stderr)
    if errors:
        raise SystemExit(1)
    cells = [line for line in lines if "cell" in line]
    print(f"reference-table: {len(cells)} cells, {sum('cannot' in line for line in cells)} of them no program can "
          f"fill; {sum(any(kind in line for kind in PLACED) for line in lines)} items of the draft placed")


if __name__ == "__main__":
    main()
