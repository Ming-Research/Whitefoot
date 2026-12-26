#!/usr/bin/env python3
"""Hold the form of the draft specification, its rule map and its verdict ledger.

spec/next/README.md defines every format this reads; the redesigned
specification is drafted there and has no authority until the switch. The
check reads spec/next/kernel-spec.md, spec/next/kernel-appendix.md,
spec/next/rules/*.tsv, tests/conformance/next/ and, for the rules and cases of
today, the active specification (spec/kernel-spec.md followed by
spec/kernel-appendix.md), tests/conformance/manifest.jsonl and
tests/conformance/annotations.jsonl. It runs no compiler. Duplicate definitions, reference resolution and a case's verdict are
judged by the conformance runner's own functions, and a rule's block is cut as
the Lean coverage check cuts it (proof/Coverage.lean, parseSpec), so this
states none of them a second time in another form.

`--self-test` builds a small repository in a temporary directory, requires the
check to pass on it, and requires each fault the check protects against to
fail it with the message that names the fault.
"""

from pathlib import Path
from typing import NamedTuple
import json
import re
import shutil
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tests" / "conformance"))
import runner  # noqa: E402

CORE = Path("spec/next/kernel-spec.md")
APPENDIX = Path("spec/next/kernel-appendix.md")
RULES = Path("spec/next/rules")
LEDGER = Path("tests/conformance/next/ledger")
READY = Path("tests/conformance/next/ready")
NEXT_CASES = Path("tests/conformance/next/cases")
MANIFEST = Path("tests/conformance/manifest.jsonl")
ANNOTATIONS = Path("tests/conformance/annotations.jsonl")
NEXT_ANNOTATIONS = Path("tests/conformance/next/annotations.jsonl")
CASES = Path("tests/conformance/cases")
LIBRARY = Path("lib/std")
# Each part of a lib/std record that the draft writes otherwise until the
# switch: the module, the part as the record has it, and as appendix B does.
DRAFT_RECORD_LINES = (
    ("process", "release_map_reserve<V: drop>(map: &Shared<ConcurrentHashMap<V>>,",
     "release_map_reserve<V: drop>(map: &ConcurrentHashMap<V>,"),
    ("time", "public opaque struct CancelState {", "public opaque nocopy struct CancelState {"),
    ("time", "cancel_fire(source: &CancelSource) -> result: unit writes(source) waits",
     "cancel_fire(source: &CancelSource) -> result: unit reads(source) waits"),
)

CORE_HEADINGS = [
    "# Kernel Specification",
    "## 1. Scope, trusted base and safety statement",
    "## 2. Execution model",
    "## 3. Lexical structure and canonical form",
    "## 4. Grammar and the construct table",
    "## 5. Modules, packages and programs",
    "## 6. Types and type properties",
    "## 7. Places, ownership and references",
    "## 8. Operations",
    "## 9. Functions, calls and effects",
    "## 10. Relations and contracts",
    "## 11. Proof",
    "## 12. Concurrency and overlap permission",
    "## 13. Rejections, diagnostics and checked compilation",
]
APPENDIX_HEADINGS = [
    "# Kernel Specification Appendices",
    "## A. Prelude",
    "## B. Host module interfaces",
    "## C. Worked example",
]
# The map file of each chapter or appendix: `## 7. ...` is 07, `## B. ...` is B.
PARTS = [f"{n:02d}" for n in range(1, 14)] + ["A", "B", "C"]
MAP_FILES = [f"{part}.tsv" for part in PARTS] + ["retired.tsv"]
MAP_HEADER = ["old", "part", "disposition", "new", "item", "note"]
DISPOSITIONS = {"keep", "merge", "renumber", "retire", "new"}
RESERVING = {"keep", "renumber", "new"}
ITEMS = {f"S{n}" for n in range(1, 12)}
CLASSES = {
    "renumbered", "transfer-keeps-facts", "relation-shape-widened",
    "derivation-stronger", "property-cell", "now-redundant", "over-ceiling",
    "tightened", "capability-retired", "run-behavior", "new-case",
}
KEY_FIELDS = {"module": str, "fn": str, "node": str, "role": str, "n": int}
# The roles of the overlap permission's obligations, which both checkers pose
# at one key (spec/next/README.md, "The verdict ledger").
PERMISSION_ROLES = {"PAR-1", "PAR-2", "PAR-3"}
# A rule id as proof/Coverage.lean's validId reads it: capitals and digits, a
# hyphen, then a digit followed by letters, digits and dots (OP-2, ENT-4.OT).
RULE = re.compile(r"[A-Z][A-Z0-9]*-[0-9][A-Za-z0-9.]*")
PART = re.compile(r"([1-9][0-9]*)-([1-9][0-9]*)")
REJECTION = re.compile(r"^Rejection: (?:none|\[([^\]]+)\] at .+, payload .+)\.$")
# The type property table (README, "The type property table"): its header, the
# rule whose block holds it and its table of values, and where its rows are.
PROPERTY_HEADER = [
    "Type form", "Parts", "Copy", "Drop", "`==`", "Placement", "Storage",
    "Subscript (slot map injective; contiguous)", "Measures", "Release does work",
    "Changes by itself", "Settles once", "Shared access (shared handle; one-word cell; host handle)", "Layout ceiling",
    "Reference origin",
]
VALUES_HEADER = ["Column", "Value", "Meaning"]
TABLE_RULE = "TYPE-12"
TYPE_CHAPTER, PRELUDE, HOST_MODULES = "06", "A", "B"
OPAQUE_FIELDS = re.compile(r"^[ \t]*(?:public[ \t]+)?opaque[ \t]+(?:(?:nocopy|nodrop)[ \t]+)?struct[ \t]+"
                    r"([A-Za-z_][A-Za-z0-9_]*)[^{]*\{([^}]*)\}", re.M)
# Appendix B's form (README, "Appendix B"): a host module's marker line, its
# record's declarations, and the header of its table of opaque structs.
MARKER = re.compile(r"^`std::([a-z_]+)`, the record `([a-z_]+)/module\.wfm`:$")
DECLARATION = re.compile(r"^(?:public )?(?:(?:opaque|nocopy|nodrop) )*(?:struct|enum|fn) ([A-Za-z_][A-Za-z_0-9]*)")
OPAQUE = re.compile(r"^(?:public )?opaque (?:(?:nocopy|nodrop) )*struct ([A-Za-z_][A-Za-z_0-9]*)")
HOST_CELLS_TABLE = "| Opaque struct | Changes by itself | Settles once |"
# The opening of a grammar fence, whose info string the grammar generator reads
# (compiler/src/syntax/grammar/generator/ebnf.rs).
GRAMMAR_FENCE = "```wf-ebnf"
# The construct forms (README, "The construct table"): the alternatives of the
# first choice group of each production of FORM_PRODUCTIONS, and the
# productions of FORM_SINGLETONS.
FORM_PRODUCTIONS = ("stmt", "let_stmt", "atom", "psuffix", "call")
FORM_SINGLETONS = ("infix_tail", "truth_apply", "proof_use")
# Tables whose rows may name constructs and types: the construct table, the
# access table, the type property table, the operation table, and every table
# keyed by production or token; and, by its whole header, the type property
# table's table of values, whose meanings name the types a value selects.
NAMING_TABLES = ("Construct", "Access", "Type form", "Operation")
EBNF_TOKEN = re.compile(r'\s*(?:("[^"]*")|([A-Za-z_][A-Za-z0-9_]*)|([()|?*+]))')
NONTERMINAL = re.compile(r"[a-z][a-z0-9_]*")
SPAN = re.compile(r"`([^`]+)`")


def headings(label, text, expected):
    """The `#` and `##` lines are exactly the expected ones, in order."""
    found = [line for line in text.splitlines() if re.match(r"^##? ", line)]
    errors = [f"{label}: missing heading '{h}'" for h in expected if h not in found]
    errors += [f"{label}: unexpected heading '{h}'" for h in found if h not in expected]
    if not errors and found != expected:
        errors.append(f"{label}: headings out of order: {found}")
    return errors


def rule_of(line):
    """The rule id a line opens, as Coverage.lean's ruleIdOf reads it."""
    if not line.startswith("["):
        return None
    body = line[1:].split("]", 1)
    return body[0] if len(body) == 2 and RULE.fullmatch(body[0]) else None


def blocks_of(text):
    """Each rule's block, cut as Coverage.lean's parseSpec cuts it.

    A block runs from the line that opens a rule id, a sub-id such as
    `ENT-3.S7` included, to the next such line or heading outside a code fence.
    Its counted lines leave out blank lines and the fence lines themselves;
    lines inside a fence are counted. Each block is (id, chapter, first line
    number, counted lines), its chapter the map file part of the `##` heading
    above it.
    """
    blocks, current, fence, chapter = [], None, False, None
    for number, line in enumerate(text.split("\n"), 1):
        if line.startswith("```"):
            fence = not fence
        elif not fence and rule_of(line):
            current = (rule_of(line), chapter, number, [line])
            blocks.append(current)
        elif not fence and re.match(r"^#{1,6} ", line):
            current = None
            heading = re.match(r"^## ([0-9]+|[A-C])\. ", line)
            if heading:
                chapter = heading[1] if heading[1].isalpha() else f"{int(heading[1]):02d}"
        elif line.strip() and current is not None:
            current[3].append(line)
    return blocks


def form_errors(label, blocks):
    """The fixed rule form: one Rejection line, the block's last, naming its rule."""
    errors = []
    for rule, _, start, lines in blocks:
        where = f"{label}:{start}: [{rule}]"
        rejections = [line for line in lines if line.startswith("Rejection:")]
        if not rejections:
            errors.append(f"{where} has no Rejection line")
            continue
        if len(rejections) > 1:
            errors.append(f"{where} has {len(rejections)} Rejection lines; a rule owns one rejection")
            continue
        if lines[-1] != rejections[0]:
            errors.append(f"{where}: its Rejection line is not its last line")
        form = REJECTION.match(rejections[0])
        if not form:
            errors.append(f"{where}: malformed Rejection line '{rejections[0]}'")
        elif form[1] is not None and form[1] != rule:
            errors.append(f"{where}: its Rejection line names [{form[1]}], not its own rule")
    return errors


def numbered_parts(text):
    """Each chapter's or appendix's lines with their numbers, keyed as blocks_of keys a chapter."""
    parts, part, fence = {}, None, False
    for number, line in enumerate(text.split("\n"), 1):
        if line.startswith("```"):
            fence = not fence
        heading = None if fence else re.match(r"^## ([0-9]+|[A-C])\. ", line)
        if heading:
            part = heading[1] if heading[1].isalpha() else f"{int(heading[1]):02d}"
        if part is not None:
            parts.setdefault(part, []).append((number, line))
    return parts


def numbered_tables(numbered):
    """The tables among numbered lines outside code fences: (header line, header cells, rows).

    A table is a run of lines that start with `|`: its first line is the
    header, a line of dashes after it is skipped, and each row is (line, cells).
    """
    tables, current, fence = [], None, False
    for number, line in numbered:
        if line.startswith("```"):
            fence, current = not fence, None
        elif fence or not line.startswith("|"):
            current = None
        elif current is None:
            current = (number, table_cells(line), [])
            tables.append(current)
        elif not current[2] and all(re.fullmatch(r":?-+:?", cell) for cell in table_cells(line)):
            continue
        else:
            current[2].append((number, table_cells(line)))
    return tables


def numbered_fences(numbered):
    """The text of each code fence among numbered lines."""
    fences, current = [], None
    for _, line in numbered:
        if line.startswith("```"):
            if current is None:
                current = []
            else:
                fences.append("\n".join(current))
                current = None
        elif current is not None:
            current.append(line)
    return fences


def block_span(text, rule):
    """The first and last line numbers of a rule's block, cut as blocks_of cuts it, or None."""
    first, fence, number = None, False, 0
    for number, line in enumerate(text.split("\n"), 1):
        if line.startswith("```"):
            fence = not fence
        elif not fence and (rule_of(line) or re.match(r"^#{1,6} ", line)):
            if first is not None:
                return first, number - 1
            if rule_of(line) == rule:
                first = number
    return (first, number) if first is not None else None


def form_name(form):
    """The declared name a form of a Type form cell names: `Clock` for `std::time::Clock`."""
    name = re.match(r"&?([A-Za-z_][A-Za-z0-9_]*(?:::[A-Za-z_][A-Za-z0-9_]*)*)", form)
    return name[1].split("::")[-1] if name else None


def type_names(form):
    """The names of two or more letters starting with a capital that a form holds."""
    return {word for word in re.findall(r"[A-Za-z_][A-Za-z0-9_]*", form)
            if word[0].isupper() and sum(letter.isalpha() for letter in word) >= 2}


def values_of(label, rows):
    """Each property column's values, as patterns, read from the table of values.

    A value is written in backticks, and an `N` in it stands for a decimal number.
    """
    values, errors = {}, []
    for number, cells in rows:
        where = f"{label}:{number}"
        if len(cells) != len(VALUES_HEADER):
            errors.append(f"{where}: a row of the table of values has {len(VALUES_HEADER)} cells")
            continue
        column, value, _ = cells
        if column not in PROPERTY_HEADER[1:]:
            errors.append(f"{where}: '{column}' is no column of the type property table")
            continue
        written = re.fullmatch(r"`([^`]+)`", value)
        if not written:
            errors.append(f"{where}: the value {value!r} is not written in backticks")
            continue
        values.setdefault(column, []).append(re.compile(re.sub(r"\bN\b", "[0-9]+", re.escape(written[1]))))
    for column in PROPERTY_HEADER[1:]:
        if column not in values:
            errors.append(f"{label}: the table of values gives column '{column}' no value")
    return values, errors


def name_pattern(names):
    """A pattern that finds any of `names` as a whole word, or None for no names."""
    if not names:
        return None
    return re.compile(r"\b(" + "|".join(sorted(map(re.escape, names), key=len, reverse=True)) + r")\b")


def named_type_errors(text, part, names, coded):
    """Each name of `names` that a rule block of `part` writes outside a table or a code fence,
    and each name of `coded` that such a block writes in inline code.

    This is the type half of README's condition that a rule's text names no
    construct, type or host declaration; the construct table adds the rest. A
    name of `coded`, such as `u64` or `unit`, is also an ordinary word, as in
    "a unit literal", so only its use in inline code names the type.
    """
    pattern, code = name_pattern(names), name_pattern(coded)
    if not pattern and not code:
        return []
    errors, fence, chapter, rule = [], False, None, None
    for number, line in enumerate(text.split("\n"), 1):
        if line.startswith("```"):
            fence = not fence
            continue
        if fence:
            continue
        if rule_of(line):
            rule = rule_of(line)
        elif re.match(r"^#{1,6} ", line):
            rule = None
            heading = re.match(r"^## ([0-9]+|[A-C])\. ", line)
            if heading:
                chapter = heading[1] if heading[1].isalpha() else f"{int(heading[1]):02d}"
            continue
        if rule is None or chapter != part or line.startswith("|"):
            continue
        found = set(pattern.findall(line)) if pattern else set()
        if code:
            found |= {name for span in re.findall(r"`([^`]+)`", line) for name in code.findall(span)}
        for name in sorted(found):
            errors.append(f"{CORE}:{number}: [{rule}] names the type {name}, which a row of the type "
                          "property table names, outside a table or a code fence")
    return errors


def table_errors(core, appendix):
    """The type property table's form (README): its header, the table of values its
    cells are made of, one row per type form, a named row for each declared opaque
    struct that needs one, and no type name in chapter 6's rules outside the tables.

    Gives the errors and the number of rows of the property tables.
    """
    errors, tables = [], []
    chapter = numbered_parts(core).get(TYPE_CHAPTER, [])
    appendices = numbered_parts(appendix)
    for label, numbered, required in ((CORE, chapter, True), (APPENDIX, appendices.get(HOST_MODULES, []), False)):
        candidates = [table for table in numbered_tables(numbered) if table[1][:1] == PROPERTY_HEADER[:1]]
        for number, header, rows in candidates:
            if header != PROPERTY_HEADER:
                errors.append(f"{label}:{number}: the type property table's header must be: "
                              + " | ".join(PROPERTY_HEADER))
            else:
                tables.append((label, rows))
        if required and not candidates:
            errors.append(f"{label}: chapter 6 has no type property table, whose header is: "
                          + " | ".join(PROPERTY_HEADER))
    span = block_span(core, TABLE_RULE)
    held = [table for table in numbered_tables(chapter)
            if table[1] == VALUES_HEADER and span and span[0] <= table[0] <= span[1]]
    if not held:
        errors.append(f"{CORE}: [{TABLE_RULE}] holds no table of values, whose header is: "
                      + " | ".join(VALUES_HEADER))
        return errors, 0
    values, form = values_of(str(CORE), held[0][2])
    errors += form
    forms, names, count = {}, set(), 0
    for label, rows in tables:
        for number, cells in rows:
            where, count = f"{label}:{number}", count + 1
            if len(cells) != len(PROPERTY_HEADER):
                errors.append(f"{where}: the row has {len(cells)} cells; the header has {len(PROPERTY_HEADER)}")
                continue
            for column, cell in zip(PROPERTY_HEADER[1:], cells[1:]):
                for value in cell.split("; "):
                    if not any(pattern.fullmatch(value) for pattern in values.get(column, [])):
                        errors.append(f"{where}: '{value}' is no value the table of values gives column '{column}'")
            for written in re.findall(r"`([^`]+)`", cells[0]):
                if written in forms:
                    errors.append(f"{where}: the type form `{written}` is also in the row at {forms[written]}")
                forms.setdefault(written, where)
                names |= type_names(written)
    named = {form_name(written) for written in forms}
    coded = {name for name in named if name and not name[0].isupper()}
    for part, every in ((PRELUDE, True), (HOST_MODULES, False)):
        for fence in numbered_fences(appendices.get(part, [])):
            for name, fields in OPAQUE_FIELDS.findall(fence):
                if (every or not fields.strip()) and name not in named:
                    kind = "opaque struct" if every else "fieldless opaque struct"
                    errors.append(f"{APPENDIX}: the {kind} {name} that appendix {part} declares is named by "
                                  "no row of the type property table" + ("" if every else "; a class row names none"))
    errors += named_type_errors(core, TYPE_CHAPTER, names, coded)
    return errors, count


def grammar_of(text):
    """Each production of the `wf-ebnf` fences: its name and right-hand side."""
    productions, kind, current = {}, None, None
    for line in text.split("\n"):
        if line.startswith("```"):
            kind = (line[3:].split() or [""])[0] if kind is None else None
            current = None
        elif kind == "wf-ebnf":
            definition = re.match(r"([a-z_][a-z0-9_]*)\s*:=(.*)", line)
            if definition:
                current = definition[1]
                productions.setdefault(current, definition[2])
            elif current and line.strip():
                productions[current] += "\n" + line
    return productions


def parse_ebnf(rhs):
    """A right-hand side as alternatives of sequences of symbols and groups.

    Each sequence and item keeps its start and end in `rhs`, so the text of an
    alternative is read back as written.
    """
    tokens = [(match.group(match.lastindex), match.start(match.lastindex), match.end(match.lastindex))
              for match in EBNF_TOKEN.finditer(rhs)]
    position = 0

    def alternatives():
        nonlocal position
        result = [sequence()]
        while position < len(tokens) and tokens[position][0] == "|":
            position += 1
            result.append(sequence())
        return result

    def sequence():
        nonlocal position
        items = []
        while position < len(tokens) and tokens[position][0] not in ("|", ")"):
            text, start, end = tokens[position]
            position += 1
            if text == "(":
                inner = alternatives()
                if position >= len(tokens) or tokens[position][0] != ")":
                    raise ValueError("unbalanced parentheses")
                item = {"group": inner, "start": start, "end": tokens[position][2]}
                position += 1
            elif text in ("?", "*", "+"):
                raise ValueError(f"'{text}' follows nothing")
            else:
                item = {"symbol": text, "start": start, "end": end}
            if position < len(tokens) and tokens[position][0] in ("?", "*", "+"):
                item["suffix"] = tokens[position][0]
                item["end"] = tokens[position][2]
                position += 1
            items.append(item)
        return {"items": items, "start": items[0]["start"] if items else 0,
                "end": items[-1]["end"] if items else 0}

    result = alternatives()
    if position != len(tokens):
        raise ValueError("unbalanced parentheses")
    return result


def first_choice(alternatives, optional=False):
    """The first `|` group in written order, at any depth, and whether it is optional."""
    if len(alternatives) > 1:
        return alternatives, optional
    for item in alternatives[0]["items"]:
        if "group" in item:
            found = first_choice(item["group"], item.get("suffix") in ("?", "*"))
            if found:
                return found
    return None


def is_nonterminal(item):
    return "symbol" in item and "suffix" not in item and NONTERMINAL.fullmatch(item["symbol"])


def form_keys(grammar):
    """The construct forms the grammar derives, as the keys of their rows, and errors.

    For a production P of FORM_PRODUCTIONS, each alternative of its first
    choice group gives: the nonterminal it is, or that nonterminal's own forms
    when it is in FORM_PRODUCTIONS; else the nonterminals of a nested group that
    is not optional and whose alternatives are each one nonterminal; else the key
    `P: <the alternative's text>`. An optional first group gives P itself too.
    """
    errors = [f"{CORE}: the grammar has no production '{name}'"
              for name in FORM_PRODUCTIONS + FORM_SINGLETONS if name not in grammar]
    if errors:
        return [], errors
    parsed = {}
    for name in FORM_PRODUCTIONS:
        try:
            parsed[name] = parse_ebnf(grammar[name])
        except ValueError as error:
            errors.append(f"{CORE}: production '{name}' cannot be read: {error}")
    if errors:
        return [], errors

    def expand(name, seen):
        return keys_of(name, seen) if name in FORM_PRODUCTIONS and name not in seen else [name]

    def keys_of(name, seen):
        seen = seen | {name}
        choice = first_choice(parsed[name])
        if choice is None:
            return [name]
        group, optional = choice
        keys = [name] if optional else []
        for alternative in group:
            items = alternative["items"]
            if len(items) == 1 and is_nonterminal(items[0]):
                keys += expand(items[0]["symbol"], seen)
                continue
            nested = [item for item in items if "group" in item and "suffix" not in item
                      and len(item["group"]) > 1
                      and all(len(a["items"]) == 1 and is_nonterminal(a["items"][0]) for a in item["group"])]
            if nested:
                for inner in nested[0]["group"]:
                    keys += expand(inner["items"][0]["symbol"], seen)
                continue
            text = grammar[name][alternative["start"]:alternative["end"]]
            keys.append(f"{name}: " + " ".join(text.split()))
        return keys

    keys = []
    for name in FORM_PRODUCTIONS:
        keys += keys_of(name, frozenset())
    return list(dict.fromkeys(keys + list(FORM_SINGLETONS))), []


def table_cells(line):
    """A table row's cells, split at the pipes a `\\|` does not escape."""
    parts = re.split(r"(?<!\\)\|", line.strip())
    return [part.strip().replace("\\|", "|") for part in parts[1:-1]]


def tables_of(text):
    """Each table outside a code fence: (header cells, [(line number, cells)])."""
    tables, fence, current = [], False, None
    for number, line in enumerate(text.split("\n"), 1):
        if line.startswith("```"):
            fence, current = not fence, None
        elif not fence and line.startswith("|"):
            if current is None:
                current = (table_cells(line), [])
                tables.append(current)
            elif not re.fullmatch(r"\|(\s*:?-+:?\s*\|)+", line.strip()):
                current[1].append((number, table_cells(line)))
        else:
            current = None
    return tables


def construct_errors(text):
    """The construct table against the grammar, and the names its rows give.

    Gives the errors and the vocabulary of the name check: each span of a
    construct row's first cell after its form key, as a construct, and each span
    of the type property table's first column, as a type.
    """
    keys, errors = form_keys(grammar_of(text))
    tables = tables_of(text)
    constructs = [rows for header, rows in tables if header[:1] == ["Construct"]]
    vocabulary = {}
    for header, rows in tables:
        if header[:1] == ["Type form"]:
            for _, cells in rows:
                for name in SPAN.findall(cells[0] if cells else ""):
                    vocabulary.setdefault(name, "type")
    if len(constructs) != 1:
        return errors + [f"{CORE}: needs one construct table, found {len(constructs)}"], vocabulary
    by_key = {}
    for number, cells in constructs[0]:
        spans = SPAN.findall(cells[0] if cells else "")
        if not spans:
            errors.append(f"{CORE}:{number}: construct row names no grammar form")
            continue
        by_key.setdefault(spans[0], []).append((number, cells[0]))
        for name in spans[1:]:
            vocabulary[name] = "construct"
    for key in keys:
        if key not in by_key:
            errors.append(f"{CORE}: construct table has no row for '{key}'")
    for key, rows in by_key.items():
        if keys and key not in keys:
            errors.append(f"{CORE}:{rows[0][0]}: construct row names no grammar form '{key}'")
        if len(rows) > 1 and not all(re.search(r"\bwhere\b", SPAN.sub("", cell)) for _, cell in rows):
            errors.append(f"{CORE}:{rows[0][0]}: rows of '{key}' do not say what selects each")
    return errors, vocabulary


def name_errors(text, vocabulary):
    """A rule's text names no construct or type outside a fence and the naming tables."""
    errors, fence, rule, table, exempt = [], False, None, False, False
    for number, line in enumerate(text.split("\n"), 1):
        if line.startswith("```"):
            fence = not fence
            continue
        if fence:
            continue
        if re.match(r"^#{1,6} ", line):
            rule = None
        elif rule_of(line):
            rule = rule_of(line)
        if line.startswith("|"):
            if not table:
                header = table_cells(line) or [""]
                exempt = header[0] in NAMING_TABLES or header[0].startswith("Production") or header == VALUES_HEADER
            table = True
            if exempt:
                continue
        else:
            table = False
        if rule is None:
            continue
        for name in SPAN.findall(line):
            if name in vocabulary:
                errors.append(f"{CORE}:{number}: [{rule}] names {vocabulary[name]} '{name}'")
    return errors


def read_map(root):
    """Rows (file, where, old, part, disposition, new) and the map's form errors."""
    rows, errors = [], []
    directory = root / RULES
    present = sorted(p.name for p in directory.iterdir()) if directory.is_dir() else []
    for name in sorted(set(present) - set(MAP_FILES)):
        errors.append(f"rule map: unexpected file {RULES / name}")
    for name in MAP_FILES:
        path = directory / name
        if not path.is_file():
            errors.append(f"rule map: missing file {RULES / name}")
            continue
        lines = path.read_text().split("\n")
        if lines and lines[-1] == "":
            lines.pop()
        if not lines or lines[0].split("\t") != MAP_HEADER:
            errors.append(f"{RULES / name}:1: header must be: {' '.join(MAP_HEADER)}")
            continue
        for number, line in enumerate(lines[1:], 2):
            where = f"{RULES / name}:{number}"
            fields = line.split("\t")
            if len(fields) != len(MAP_HEADER):
                errors.append(f"{where}: needs {len(MAP_HEADER)} tab-separated fields")
                continue
            old, part, disposition, new, item, _ = fields
            if disposition not in DISPOSITIONS:
                errors.append(f"{where}: invalid disposition '{disposition}'")
                continue
            fits = {
                "keep": RULE.fullmatch(old) and new == old,
                "renumber": RULE.fullmatch(old) and RULE.fullmatch(new) and new != old,
                "merge": RULE.fullmatch(old) and RULE.fullmatch(new) and new != old,
                "retire": RULE.fullmatch(old) and new == "-",
                "new": old == "-" and RULE.fullmatch(new),
            }[disposition]
            if not fits:
                errors.append(f"{where}: old '{old}' and new '{new}' do not fit disposition {disposition}")
                continue
            if disposition == "new":
                if part != "-":
                    errors.append(f"{where}: a new row's part is '-', not '{part}'")
                    continue
                span = None
            elif part == "all":
                span = "all"
            else:
                bounds = PART.fullmatch(part)
                if not bounds or int(bounds[1]) > int(bounds[2]):
                    errors.append(f"{where}: malformed part '{part}'; write all or FIRST-LAST")
                    continue
                span = (int(bounds[1]), int(bounds[2]))
            if item not in ITEMS:
                errors.append(f"{where}: item must be one of S1 to S11, not '{item}'")
            if (disposition == "retire") != (name == "retired.tsv"):
                errors.append(f"{where}: retire rows belong in retired.tsv, and only they")
            rows.append((name, where, old, span, disposition, new))
    return rows, errors


def coverage_errors(rule, size, spans):
    """The part rows of one old id cover its block's counted lines exactly once."""
    if spans == [(None, "all")]:
        return []
    errors, owner = [], {}
    for where, span in spans:
        if span == "all":
            errors.append(f"{where}: part all of {rule} beside other rows; parts of {rule} overlap")
            continue
        first, last = span
        if last > size:
            errors.append(f"{where}: part {first}-{last} runs past the end of {rule}'s block of {size} lines")
        for line in range(first, min(last, size) + 1):
            if line in owner:
                errors.append(f"{where}: parts of {rule} overlap at line {line} (also {owner[line]})")
                break
            owner[line] = where
    missing = [line for line in range(1, size + 1) if line not in owner]
    if missing and not errors:
        errors.append(f"rule map: line {missing[0]} of {rule}'s block is in no part"
                      + (f" ({len(missing)} lines in all)" if len(missing) > 1 else ""))
    return errors


def map_errors(rows, active):
    """The map against the active rule blocks, and the reservation conditions.

    `active` maps each id of the active specification, base ids and sub-ids,
    to the number of counted lines of its block.
    """
    errors = []
    by_old = {}
    for _, where, old, span, disposition, _ in rows:
        if old != "-":
            by_old.setdefault(old, []).append((where, span))
    for rule in sorted(set(active) - set(by_old)):
        errors.append(f"rule map: active rule {rule} is missing from the rule map")
    for rule in sorted(set(by_old) - set(active)):
        errors.append(f"rule map: {rule} is not a rule of the active specification")
    for rule, spans in sorted(by_old.items()):
        if rule in active:
            spans = [(None, "all")] if spans == [(spans[0][0], "all")] else spans
            errors += coverage_errors(rule, active[rule], spans)
    # An id is reserved by the keep, renumber or new rows of one source: one
    # old id, whose part rows may share it, or one new row.
    sources, files = {}, {}
    for name, where, old, _, disposition, new in rows:
        if disposition in RESERVING:
            sources.setdefault(new, {}).setdefault(old if old != "-" else where, where)
            files.setdefault(new, name)
            if new != old and new in by_old:
                errors.append(f"{where}: reserves {new}, which is another row's old id")
    for rule, by_source in sorted(sources.items()):
        if len(by_source) > 1:
            errors.append(f"rule map: {rule} is reserved by {len(by_source)} rows: "
                          + ", ".join(by_source.values()))
    for _, where, old, _, disposition, new in rows:
        if disposition == "merge" and new not in sources:
            errors.append(f"{where}: merge receiver {new} is reserved by no keep, renumber or new row")
    return files, errors


class Route(NamedTuple):
    """Where a case that cites an old id maps: the id's distinct surviving
    destinations, in map order, and whether the id is ambiguous, so that the
    map alone does not say which rule such a case exercises (README, "A
    case's rules")."""
    to: list
    ambiguous: bool


def destinations(rows):
    """Each old id's Route.

    An id is ambiguous where it has several destinations, and where part of
    its block retires while the rest merges into or becomes another rule: the
    case may exercise the part that is gone.
    """
    targets, partly_retired = {}, set()
    for _, _, old, _, disposition, new in rows:
        if old == "-":
            continue
        to = targets.setdefault(old, [])
        if disposition == "retire":
            partly_retired.add(old)
        elif new not in to:
            to.append(new)
    return {old: Route(to, len(to) > 1 or (len(to) == 1 and old in partly_retired and to != [old]))
            for old, to in targets.items()}


def mapped_rules(case_rules, routes):
    """A manifest case's cited ids in the redesigned language (README).

    Gives the mapped list and the ambiguous ids cited. A case that cites such
    an id has no mapped list of its own: its ledger entry or its ready line
    names the new ids, and it is never spread over every destination.
    """
    result, ambiguous = [], []
    for rule in case_rules:
        to, unsettled = routes.get(rule, Route([rule], False))
        if unsettled:
            ambiguous.append(rule)
        elif to and to[0] not in result:
            result.append(to[0])
    return result, ambiguous


class Draft(NamedTuple):
    """What the draft and the rule map say that judging a ledger line reads."""
    known: set  # the ids the draft defines or the map reserves
    routes: dict  # each old id's Route
    silent: set  # the defined rules whose Rejection line is `none`
    semantic: set  # the defined rules whose text names the semantic stage


def target_rules(expect):
    """The rules a reject EXPECT names, each once, in order."""
    if not isinstance(expect, dict) or expect.get("kind") != "reject":
        return []
    named = expect.get("diagnostics")
    rules = [item.get("rule") for item in named if isinstance(item, dict)] if named else [expect.get("rule")]
    return list(dict.fromkeys(rules))


def silent_errors(case_id, expect, draft):
    """A rejection cites a rule that rejects: not one whose Rejection line is `none`."""
    return [f"{case_id}: the target rejects by {rule}, whose Rejection line is none"
            for rule in target_rules(expect) if rule in draft.silent]


def key_errors(label, key):
    """An obligation key names each component of DIAG-2's terminal root once."""
    if not isinstance(key, dict):
        return [f"{label}: must be an object or null"]
    errors = [f"{label}: key lacks {field}" for field in KEY_FIELDS if field not in key]
    errors += [f"{label}: key has unknown field {field}" for field in sorted(set(key) - set(KEY_FIELDS))]
    for field, kind in KEY_FIELDS.items():
        value = key.get(field)
        if field in key and (type(value) is not kind or (kind is str and not value)
                             or (kind is int and value < 0)):
            errors.append(f"{label}: {field} must be a "
                          + ("nonempty string" if kind is str else "nonnegative integer"))
    return errors


def obligation_errors(where, obligations):
    if not isinstance(obligations, list) or not obligations:
        return [f"{where}: obligations must be a nonempty list"]
    errors = []
    for position, pair in enumerate(obligations):
        label = f"{where}: obligations[{position}]"
        if not isinstance(pair, dict) or set(pair) != {"old", "new", "why"}:
            errors.append(f"{label}: fields must be old, new and why")
            continue
        if pair["old"] is None and pair["new"] is None:
            errors.append(f"{label}: old and new are both null")
        roles = {pair[end].get("role") for end in ("old", "new") if isinstance(pair[end], dict)}
        if roles & PERMISSION_ROLES:
            if pair["old"] is None or pair["new"] is None:
                errors.append(f"{label}: a permission pair needs both ends")
            elif pair["old"] != pair["new"]:
                errors.append(f"{label}: a permission pair's two ends must be one key")
        for end in ("old", "new"):
            if pair[end] is not None:
                errors += key_errors(f"{label}.{end}", pair[end])
        if not isinstance(pair["why"], str) or not pair["why"]:
            errors.append(f"{label}: why must be a nonempty string")
    return errors


def read_ledger(root, part=LEDGER):
    """The lines by case id of the ledger, or of the ready lines when `part` is
    READY, and the errors of each line's form. A ready line has the ledger's
    form and says in `waits` what its target waits for."""
    errors, entries = [], {}
    kind, waits = ("ready line", {"waits"}) if part == READY else ("ledger entry", set())
    directory = root / part
    for path in sorted(directory.glob("*.jsonl")) if directory.is_dir() else []:
        for number, line in enumerate(path.read_text().splitlines(), 1):
            where = f"{part / path.name}:{number}"
            if not line.strip():
                continue
            try:
                entry = json.loads(line)
            except ValueError:
                entry = None
            if not isinstance(entry, dict):
                errors.append(f"{where}: is not a JSON object")
                continue
            fields = set(entry)
            verdict = ("target" in fields) + ("removed" in fields)
            needed = {"id", "class", "why"} | waits
            allowed = needed | {"rules", "obligations", "target", "removed", "replaced_by"}
            if not needed <= fields or fields - allowed:
                errors.append(f"{where}: fields must be id, target or removed, class, why"
                              + (", waits" if waits else "") + " and optional replaced_by, rules and obligations")
                continue
            if verdict != 1:
                errors.append(f"{where}: an entry has exactly one of target and removed")
                continue
            if "removed" in fields and (entry["removed"] is not True or "replaced_by" not in fields
                                        or "rules" in fields):
                errors.append(f"{where}: a removed entry is removed: true with replaced_by and no rules")
                continue
            if "target" in fields and "replaced_by" in fields:
                errors.append(f"{where}: replaced_by belongs to a removed entry")
                continue
            case_id = entry["id"]
            words = [entry[field] for field in ["id", "why", *sorted(waits)]]
            if not all(isinstance(word, str) and word.strip() for word in words):
                errors.append(f"{where}: id and why{' and waits' if waits else ''} must be nonempty strings")
                continue
            if entry["class"] not in CLASSES:
                errors.append(f"{where}: unknown class {entry['class']!r}")
            if "obligations" in fields:
                errors += obligation_errors(where, entry["obligations"])
            if case_id in entries:
                errors.append(f"{where}: case {case_id} already has a {kind} at {entries[case_id][0]}")
                continue
            entries[case_id] = (where, entry)
    return entries, errors


class Suite(NamedTuple):
    """The manifest's cases by id and both directories' case sources."""
    manifest: dict
    sources: set
    next_sources: set
    root: Path

    def new_source(self, case_id):
        return f"{case_id}.wf" in self.next_sources or f"{case_id}/" in self.next_sources

    def sources_of(self, case_id):
        """The source names a case is validated against, and their directory."""
        if case_id in self.manifest:
            return self.sources, self.root / CASES
        return self.next_sources, self.root / NEXT_CASES


def read_suite(root):
    cases, _ = load_manifest(root / MANIFEST)
    next_cases = root / NEXT_CASES
    return Suite({case.get("id"): case for case in cases}, runner.case_source_names(root / CASES),
                 runner.case_source_names(next_cases) if next_cases.is_dir() else set(), root)


def line_errors(where, entry, suite, draft, new_cases):
    """One ledger entry or ready line against the manifest, the sources and the
    map; `new_cases` are the ids a `replaced_by` may name."""
    case_id = entry["id"]
    in_manifest = case_id in suite.manifest
    if not in_manifest and not suite.new_source(case_id):
        return [f"{where}: case {case_id} names no manifest case and no case source in {NEXT_CASES}"]
    if entry["class"] == "new-case" and in_manifest:
        return [f"{where}: new-case entry {case_id} has a manifest case"]
    if entry["class"] != "new-case" and not in_manifest:
        return [f"{where}: case {case_id} has no manifest case and is not a new-case entry"]
    cited = suite.manifest[case_id].get("rules") or [] if in_manifest else []
    if "removed" in entry:
        if entry["class"] == "new-case":
            return [f"{where}: a new-case entry is not removed"]
        replaced = entry["replaced_by"]
        if not isinstance(replaced, list) or not all(isinstance(r, str) for r in replaced):
            return [f"{where}: replaced_by must be a list of case ids"]
        errors = [f"{where}: replacement {replacement} has no new-case entry"
                  for replacement in replaced if replacement not in new_cases]
        if not replaced:
            if entry["class"] != "capability-retired":
                errors.append(f"{where}: an empty replacement needs class capability-retired")
            if not any(rule in draft.routes and not draft.routes[rule].to for rule in cited):
                errors.append(f"{where}: an empty replacement needs a cited rule that retires whole")
        return errors
    if "rules" in entry:
        rules = entry["rules"]
    else:
        rules, ambiguous = mapped_rules(cited, draft.routes)
        if ambiguous:
            return [f"{where}: {case_id} cites {', '.join(ambiguous)}, which the map alone does not "
                    "settle; the entry must give rules"]
    sources, directory = suite.sources_of(case_id)
    found = runner.expectation_errors(case_id, entry["target"], rules, draft.known, sources, directory)
    return [f"{where}: {error}" for error in found + silent_errors(case_id, entry["target"], draft)]


def is_owed(case, suite, draft):
    """Whether a manifest case's mapped verdict does not stand by itself: it
    cites an ambiguous id, fails the runner's validation, or rejects by a rule
    that rejects nothing. Gives that and whether an ambiguous id is the reason."""
    rules, ambiguous = mapped_rules(case.get("rules") or [], draft.routes)
    if ambiguous:
        return True, True
    expect = case.get("expect")
    mapped = [rule for item in rejections(expect, draft.routes) for rule in item["rules"]]
    return bool(runner.expectation_errors(case["id"], expect, rules, draft.known, suite.sources, suite.root / CASES)
                or any(rule in draft.silent for rule in mapped)), False


def poses_obligation(entry, draft):
    """Whether an entry's verdict comes from the semantic stage, where
    obligations are: every one but a rejection by rules judged before it."""
    rules = target_rules(entry.get("target"))
    return not rules or any(rule in draft.semantic for rule in rules)


def ledger_errors(root, draft):
    """Each entry and ready line against the manifest, the map and each other,
    and how many there are: the entries, the ready lines, and the manifest
    cases whose verdict only a ready line gives, those citing an ambiguous id
    counted apart."""
    entries, errors = read_ledger(root)
    ready, malformed = read_ledger(root, READY)
    errors += malformed
    suite = read_suite(root)
    in_ledger, in_either = (
        {case_id for part in parts for case_id, (_, entry) in part.items() if entry["class"] == "new-case"}
        for parts in ((entries,), (entries, ready)))
    for where, entry in entries.values():
        errors += line_errors(where, entry, suite, draft, in_ledger)
    for case_id, (where, line) in ready.items():
        errors += line_errors(where, line, suite, draft, in_either)
        if case_id not in entries:
            continue
        # The entry holds what the draft's rules reach today and the ready line
        # what the draft's text gives, so the two differ; the obligation that
        # differs is written down for the side-by-side comparison.
        _, entry = entries[case_id]
        if all(entry.get(field) == line.get(field) for field in ("target", "removed", "replaced_by")):
            errors.append(f"{where}: case {case_id}'s ledger entry has the ready line's target; delete the ready line")
        elif "obligations" not in entry and poses_obligation(entry, draft):
            errors.append(f"{where}: case {case_id} also has a ledger entry, which must pair the obligation the "
                          "two targets differ in")
    for name in sorted(suite.next_sources):
        case_id = name.removesuffix(".wf").removesuffix("/")
        if case_id not in entries and case_id not in ready:
            errors.append(f"{NEXT_CASES / case_id}: no ledger entry and no ready line names this case")
    waiting = waiting_ambiguous = 0
    for case_id, case in suite.manifest.items():
        if case_id in entries:
            continue
        owed, ambiguous = is_owed(case, suite, draft)
        if owed and case_id not in ready:
            errors.append(f"{MANIFEST}: case {case_id} needs a ledger entry or a ready line: "
                          + ("it cites an id the map alone does not settle" if ambiguous
                             else "its mapped verdict does not stand under the draft's rules"))
        waiting += owed
        waiting_ambiguous += ambiguous
    return len(entries), len(ready), waiting, waiting_ambiguous, errors


def rejections(expect, routes):
    """Each rejection an EXPECT names, its rule mapped through `routes`.

    A rejection gives the ids its rule maps to (several where the map splits
    the rule, and none where it retires), and, for an entry of the `diagnostics` form or a pinned span,
    the source ordinal and the first byte it names; an accept or run EXPECT
    names none. An EXPECT a ledger entry gives is in new ids already, so it is
    read with no routes.
    """
    if not isinstance(expect, dict) or expect.get("kind") != "reject":
        return []
    named = expect.get("diagnostics") or [
        {"rule": expect.get("rule"), "source_ordinal": 0 if "span" in expect else None,
         "byte_start": expect["span"]["start"] if "span" in expect else None}]
    return [{"rules": routes[item.get("rule")].to if item.get("rule") in routes else [item.get("rule")],
             "source_ordinal": item.get("source_ordinal"), "byte_start": item.get("byte_start")}
            for item in named if isinstance(item, dict)]


def fences_of(lines):
    """Each code fence among `lines`: the index of its opening line and its text."""
    result, opening = [], None
    for index, line in enumerate(lines):
        if not line.startswith("```"):
            continue
        if opening is None:
            opening = index
        else:
            result.append((opening, "".join(inner + "\n" for inner in lines[opening + 1:index])))
            opening = None
    return result


ENTRIES = re.compile(r"(?:reads|writes)\([^()]*\)(?:, (?:reads|writes)\([^()]*\))*")


def without_entry_order(record):
    """A record with each effect row's entries in one order. The library's rows
    are the active specification's text until the switch, and the draft's EFF-1
    orders the entries of a category."""
    return ENTRIES.sub(lambda row: ", ".join(sorted(row[0].split(", "))), record)


def host_errors(root, core, appendix):
    """Appendix B against the library, and the core against appendix B (README).

    Appendix B's first fence is the host modules' graph rows, each a row of
    lib/std/modules.wfg. Each module of those rows, in their order, has its
    marker line, then its record's fence, which equals its lib/std record
    outside DRAFT_RECORD_LINES and but for the order of an effect row's
    entries, then a table with one row per opaque struct the record declares.
    A further fence that begins with a function gives bodies: the header of
    each is that of a function the record declares, which has one body.
    The core names none of the records' declarations outside the rows of the
    naming tables name_errors exempts and grammar fences: in prose and in
    another table's row inside backticks, in any other fence as an identifier.
    Gives the errors and the number of records checked.
    """
    errors = []
    lines = appendix.split("\n")
    heading = APPENDIX_HEADINGS[2]
    if heading not in lines:
        return errors, 0
    start = lines.index(heading) + 1
    end, fence = len(lines), False
    for index in range(start, len(lines)):
        if lines[index].startswith("```"):
            fence = not fence
        elif not fence and lines[index].startswith("## "):
            end = index
            break
    section = lines[start:end]

    def where(index):
        return f"{APPENDIX}:{start + index + 1}"

    fences = fences_of(section)
    if not fences:
        return [f"{APPENDIX}: appendix B states no graph rows of the host modules"], 0
    graph_file = root / LIBRARY / "modules.wfg"
    library = set(graph_file.read_text().splitlines()) if graph_file.is_file() else set()
    graph_at, graph = fences[0]
    modules = []
    for row in graph.splitlines():
        if row not in library:
            errors.append(f"{where(graph_at)}: graph row '{row}' is not a row of {LIBRARY / 'modules.wfg'}")
        modules.append(re.match(r"(?:pkg::([a-z_]+): )?", row)[1])
    markers = []
    for index, line in enumerate(section):
        marker = MARKER.match(line)
        if marker and marker[1] != marker[2]:
            errors.append(f"{where(index)}: the marker names std::{marker[1]} and the record of {marker[2]}")
        elif marker:
            markers.append((index, marker[1]))
    marked = [module for _, module in markers]
    if marked != modules:
        errors.append(f"{APPENDIX}: appendix B's records are {marked}, not the graph rows' modules {modules} in order")

    declared = {}
    for position, (at, module) in enumerate(markers):
        stop = markers[position + 1][0] if position + 1 < len(markers) else len(section)
        record = next(((opening, text) for opening, text in fences if at < opening < stop), None)
        if record is None or any(line.strip() for line in section[at + 1:record[0]]):
            errors.append(f"{where(at)}: std::{module}'s marker is not followed by its record's fence")
            continue
        path = LIBRARY / module / "module.wfm"
        if not (root / path).is_file():
            errors.append(f"{where(at)}: std::{module} has no record {path}")
        else:
            expected = (root / path).read_text()
            for changed, active, draft in DRAFT_RECORD_LINES:
                if changed == module and expected.count(active) != 1:
                    errors.append(f"{path}: does not have once the part the draft changes, '{active}'")
                elif changed == module:
                    expected = expected.replace(active, draft)
            if without_entry_order(record[1]) != without_entry_order(expected):
                errors.append(f"{where(record[0])}: the record of std::{module} differs from {path}")
        headers = dict(re.findall(r'^public (fn ([a-z_0-9]+)\b.*?)(?: doc ".*")?;$', record[1], re.M))
        headers = {name: without_entry_order(header) for header, name in headers.items()}
        bodies = set()
        for opening, text in fences:
            if not (record[0] < opening < stop and text.startswith("fn ")):
                continue
            for line in text.splitlines():
                body = re.match(r"(fn ([a-z_0-9]+)\b.*) \{$", line)
                if body and headers.get(body[2]) != without_entry_order(body[1]):
                    errors.append(f"{where(opening)}: the body of {body[2]} has another header than std::{module}'s record")
                elif body and body[2] in bodies:
                    errors.append(f"{where(opening)}: {body[2]} of std::{module} has a second body")
                elif body:
                    bodies.add(body[2])
        opaque = set()
        for line in record[1].splitlines():
            if DECLARATION.match(line):
                declared.setdefault(DECLARATION.match(line)[1], module)
            if OPAQUE.match(line):
                opaque.add(OPAQUE.match(line)[1])
        tables = [index for index in range(at, stop) if section[index] == HOST_CELLS_TABLE]
        if len(tables) != 1:
            errors.append(f"{where(at)}: std::{module} has {len(tables)} tables '{HOST_CELLS_TABLE}'; it needs one")
            continue
        rows, seen = section[tables[0] + 2:], set()
        for offset, row in enumerate(rows):
            if not row.startswith("|"):
                break
            cells = [cell.strip() for cell in row.strip("|").split("|")]
            name = re.fullmatch(r"`([A-Za-z_][A-Za-z_0-9]*)`", cells[0])
            label = where(tables[0] + 2 + offset)
            if len(cells) != 3 or not name or not {cells[1], cells[2]} <= {"yes", "no"}:
                errors.append(f"{label}: malformed row '{row}'; write | `Name` | yes | no |, each cell yes or no")
            elif name[1] not in opaque:
                errors.append(f"{label}: row `{name[1]}` names no opaque struct of std::{module}'s record")
            elif name[1] in seen:
                errors.append(f"{label}: opaque struct {name[1]} of std::{module} has a second row")
            else:
                seen.add(name[1])
        for name in sorted(opaque - seen):
            errors.append(f"{where(tables[0])}: opaque struct {name} of std::{module} has no row in its table")

    # Outside a fence a name is code only inside backticks; inside a fence
    # every identifier is code. A grammar fence and the rows of a naming
    # table, the tables name_errors exempts, may name one.
    opening, table, exempt = None, False, False
    for number, line in enumerate(core.split("\n"), 1):
        if line.startswith("```"):
            opening = line if opening is None else None
            continue
        if opening is None and line.startswith("|"):
            if not table:
                first = (table_cells(line) or [""])[0]
                exempt = first in NAMING_TABLES or first.startswith("Production")
            table = True
            if exempt:
                continue
        elif opening is None:
            table = False
        if (opening or "").startswith(GRAMMAR_FENCE):
            continue
        code = [line] if opening is not None else re.findall(r"`([^`]+)`", line)
        for word in (word for span in code for word in re.findall(r"[A-Za-z_][A-Za-z_0-9]*", span)):
            if word in declared:
                errors.append(f"{CORE}:{number}: names the host declaration `{word}` of std::{declared[word]} "
                              "outside the tables and the grammar; appendix B states it")
    return errors, len(markers)


def load_manifest(path):
    cases, annots = [], []
    for line in path.read_text().splitlines():
        line = line.strip()
        if line and not line.startswith("#"):
            row = json.loads(line)
            (cases if "id" in row else annots).append(row)
    return cases, annots


def check(root):
    """Every fault found, and a summary line when there is none."""
    errors, summary, _ = checked(root)
    return errors, summary


def checked(root):
    """check's faults and summary, with what the overlay reads of the draft."""
    errors = []
    texts = {}
    for path, expected in ((CORE, CORE_HEADINGS), (APPENDIX, APPENDIX_HEADINGS)):
        if not (root / path).is_file():
            errors.append(f"{path}: missing")
            continue
        texts[path] = (root / path).read_text()
        errors += headings(str(path), texts[path], expected)
    if len(texts) != 2:
        return errors, None, Draft(set(), {}, set(), set())

    active = {rule: len(lines) for rule, _, _, lines in
              blocks_of(runner.active_spec_text(root))}
    rows, form = read_map(root)
    errors += form
    reserved, reservation = map_errors(rows, active)
    errors += reservation

    core, appendix = texts[CORE], texts[APPENDIX]
    core_lines = core.count("\n") + (0 if core.endswith("\n") else 1)
    defined = set()
    try:
        defined = runner.specification_rules(core + ("" if core.endswith("\n") else "\n") + appendix,
                                             frozenset(reserved))
    except ValueError as error:
        def located(match):
            number = int(match[1])
            path, number = (CORE, number) if number <= core_lines else (APPENDIX, number - core_lines)
            return f"{path}:{number}"
        errors.append(re.sub(r"specification line ([0-9]+)", located, str(error)))

    written, silent, semantic = 0, set(), set()
    for path in (CORE, APPENDIX):
        blocks = blocks_of(texts[path])
        written += len(blocks)
        silent |= {rule for rule, _, _, lines in blocks if lines[-1] == "Rejection: none."}
        semantic |= {rule for rule, _, _, lines in blocks if any("semantic stage" in line for line in lines)}
        errors += form_errors(str(path), blocks)
        for rule, part, _, _ in blocks:
            if rule not in reserved:
                errors.append(f"{path}: [{rule}] is defined but reserved by no map row")
            elif part is None or reserved[rule] != f"{part}.tsv":
                errors.append(f"{path}: [{rule}] is defined in part {part} but reserved in {RULES / reserved[rule]}")
    table, property_rows = table_errors(core, appendix)
    errors += table

    hosts, records = host_errors(root, core, appendix)
    errors += hosts

    constructs, vocabulary = construct_errors(core)
    errors += constructs
    errors += name_errors(core, vocabulary)

    draft = Draft(defined | set(reserved), destinations(rows), silent, semantic)
    entries, ready, waiting, ambiguous, ledger = ledger_errors(root, draft)
    errors += ledger
    annotations, faults = overlaid_annotations(root, draft)
    errors += faults
    if errors:
        return errors, None, draft
    covered = {rule for line in overlay(root, draft) for rule in line["rules"]}
    covered |= {annotation["rule"] for annotation in annotations}
    uncovered = sorted(rule for rule in defined - covered if "." not in rule)
    sub = sum(1 for rule in active if "." in rule)
    summary = (f"spec-next: {len(rows)} map rows cover {len(active)} rule blocks "
               f"({len(active) - sub} rules, {sub} sub-ids); {len(reserved)} reserved ids, "
               f"{written} rules written, {property_rows} type property rows, "
               f"{records} host module records equal to {LIBRARY}, {entries} ledger entries, "
               f"{ready} ready lines; {waiting} manifest cases owe a ledger entry and wait in a ready line, "
               f"{ambiguous} of them citing an id the map alone does not settle; "
               f"{len(annotations)} annotations; {len(uncovered)} draft rules covered by neither a case "
               f"nor an annotation" + (f": {' '.join(uncovered)}" if uncovered else ""))
    return errors, summary, draft


def read_annotations(path):
    return load_manifest(path)[1] if path.is_file() else []


def overlaid_annotations(root, draft):
    """The draft's coverage annotations (README, "The overlay"), and the faults.

    An annotation of today keeps its rule's id where that is a destination,
    else takes the one destination; a retired rule's is dropped. A line of
    NEXT_ANNOTATIONS replaces the one that would name its rule, settles an
    annotation whose rule has several destinations and no own id, or adds one.
    """
    errors, written = [], {}
    for annotation in read_annotations(root / NEXT_ANNOTATIONS):
        rule = annotation.get("rule")
        where = f"{NEXT_ANNOTATIONS}: {rule}"
        if set(annotation) != {"rule", "covered_by", "reason"} or not all(annotation.values()):
            errors.append(f"{where}: fields must be rule, covered_by and reason, each nonempty")
        elif rule not in draft.known:
            errors.append(f"{where}: the draft neither defines nor reserves this rule")
        elif rule in written:
            errors.append(f"{where}: annotated twice")
        else:
            written[rule] = annotation
    result, sources = dict(written), {}
    for annotation in read_annotations(root / ANNOTATIONS):
        rule = annotation["rule"]
        to = draft.routes.get(rule, Route([rule], False)).to
        if not to:
            continue
        if rule not in to and len(to) > 1:
            if not any(new in written for new in to):
                errors.append(f"{ANNOTATIONS}: {rule} goes to {', '.join(to)}: write the annotation of each "
                              f"that no case covers in {NEXT_ANNOTATIONS}")
            continue
        new = rule if rule in to else to[0]
        if new in written:
            continue
        if new in result:
            errors.append(f"{ANNOTATIONS}: {sources[new]} and {rule} both become {new}: "
                          f"write its annotation in {NEXT_ANNOTATIONS}")
            continue
        result[new], sources[new] = annotation | {"rule": new}, rule
    return list(result.values()), errors


def overlay(root, draft):
    """The overlaid verdict table (README, "The overlay"), one line per case.

    Each line gives a case's id; its source relative to the repository, a
    `.wf` file or a module-form directory; its `expect` and `rules`, those of
    its ready line, else of its ledger entry, else the manifest's EXPECT and
    the mapped rules; whether it is `owed`, having no line of either kind
    while its mapped verdict does not stand; the `destinations` of each
    ambiguous id it cites; and its `rejections`. A ready line goes first
    because it gives the draft's text's verdict where the entry gives the one
    reached today. A case the line that counts removes has no line here, and a
    `new-case` line's case has one, its source under `NEXT_CASES`. The Lean
    model reads this table through `proof/Overlay.lean` (`lake exe syntax`,
    `lake exe runs`) and keeps no map or ledger logic of its own, so the
    overlay is defined only here.
    """
    entries, _ = read_ledger(root)
    ready, _ = read_ledger(root, READY)
    verdicts = {case_id: line for case_id, (_, line) in [*entries.items(), *ready.items()]}
    suite = read_suite(root)

    def row(case_id, sources, directory, line, rules, ambiguous):
        source = directory / case_id if f"{case_id}/" in sources else directory / f"{case_id}.wf"
        if line is None:
            case = suite.manifest[case_id]
            expect, read, owed = case.get("expect"), draft.routes, is_owed(case, suite, draft)[0]
        else:
            expect, rules, read, owed = line["target"], line.get("rules", rules), {}, False
        return {"id": case_id, "source": str(source), "expect": expect, "rules": rules, "owed": owed,
                "destinations": {rule: draft.routes[rule].to for rule in ambiguous},
                "rejections": rejections(expect, read)}

    lines = []
    for case_id, case in suite.manifest.items():
        line = verdicts.get(case_id)
        if line is not None and "removed" in line:
            continue
        rules, ambiguous = mapped_rules(case.get("rules") or [], draft.routes)
        lines.append(row(case_id, suite.sources, CASES, line, rules, ambiguous))
    for case_id, line in verdicts.items():
        if line["class"] == "new-case" and "target" in line:
            lines.append(row(case_id, suite.next_sources, NEXT_CASES, line, [], []))
    return lines


# The self-test's repository: an active specification of seven rules and one
# sub-id, a manifest of seven cases, and a draft that maps every block and
# writes two rules. OLD-7 is split into two parts with two destinations, and
# its block has a blank line and a fenced line, which parseSpec leaves out and
# counts: its counted lines are the id line, the second, the third and the
# fenced one.
FIXTURE_ACTIVE = """# Kernel Specification

[OLD-1] Kept.
[OLD-2] Merged. See [OLD-1].
[OLD-3] Retired.
[OLD-4] Renumbered.
[OLD-5] Kept in the appendix.
[OLD-6] Kept.
[OLD-7] Split.
Its second line.

Its third line, after a blank one.
```text
a fenced line
```
[OLD-7.S1]
A sub-id block.

## Later
"""
def table_line(cells):
    return "| " + " | ".join(cells) + " |"


# The fixture's type property table: TYPE-12 holds a table of values with at
# least one value per column, and the table itself, whose rows name two forms of
# one declared name, `Thing<T, N>` and `Thing<T>`, which are two type forms, and
# the class row of a fieldless opaque struct. Appendix A declares `Thing`, and
# appendix B's record of std::clock the fieldless `Tick`, which a row of
# appendix B's own property table names, and `Stamp`, which has fields and
# needs no row.
FIXTURE_VALUES = [
    ("Parts", "none"), ("Parts", "elements owned"),
    ("Copy", "by parts"), ("Drop", "by parts"), ("`==`", "by parts"), ("`==`", "no"),
    ("Placement", "any"), ("Placement", "cell content"), ("Storage", "inline"),
    (PROPERTY_HEADER[7], "none"), (PROPERTY_HEADER[7], "offset"), (PROPERTY_HEADER[7], "injective"),
    ("Measures", "none"), ("Measures", "len exact"), ("Release does work", "no"),
    ("Release does work", "parts"), ("Changes by itself", "no"), ("Changes by itself", "yes"),
    ("Changes by itself", "by host table"), ("Settles once", "no"), ("Settles once", "by host table"),
    (PROPERTY_HEADER[12], "none"), (PROPERTY_HEADER[12], "host handle"),
    ("Layout ceiling", "(N, N)"), ("Reference origin", "none"),
]
# A meaning may name a type, as the value `elements owned` does here.
MEANINGS = {("Parts", "elements owned"): "Each index step selects an element, as of a `Thing<T>`."}
VALUE_LINES = [table_line([column, f"`{value}`", MEANINGS.get((column, value), "its meaning")])
               for column, value in FIXTURE_VALUES]
THING_N = ["`Thing<T, N>`", "elements owned", "by parts", "by parts", "by parts", "any", "inline",
           "offset; injective", "len exact", "parts", "no", "no", "none", "(8, 8)", "none"]
THING = ["`Thing<T>`", "elements owned", "by parts", "by parts", "no", "cell content", "inline",
         "offset; injective", "len exact", "parts", "no", "no", "none", "(16, 8)", "none"]
CLASS = ["a fieldless opaque struct that no row names", "none", "by parts", "by parts", "by parts",
         "any", "inline", "none", "none", "no", "by host table", "by host table", "none", "(32, 16)", "none"]
TICK = ["`std::clock::Tick`", "none", "by parts", "by parts", "by parts", "any",
          "inline", "none", "none", "no", "by host table", "by host table", "host handle", "(32, 16)", "none"]
WORD = ["`word`"] + CLASS[1:]
PROPERTY_LINES = [table_line(PROPERTY_HEADER), table_line(["---"] * len(PROPERTY_HEADER))]
FIXTURE_TABLE = "\n".join(
    ["[TYPE-12] Every type form has one row.", "", table_line(VALUES_HEADER), table_line(["---"] * 3)]
    + VALUE_LINES + [""] + PROPERTY_LINES + [table_line(row) for row in (THING_N, THING, CLASS, WORD)]
    + ["", "A word in prose, not in inline code, is no type's name.", "Rejection: none.", ""])

# NEW-1 carries a grammar of 15 construct forms, a construct table with a row
# for each and two `where` rows for `call`, a table keyed by production and a
# type table that name constructs and a type where a rule may, and a fence
# that names one.
FIXTURE_GRAMMAR = """```wf-ebnf FIX
stmt      := let_stmt | set_stmt | expr_stmt
let_stmt  := "let" ( IDENT "=" ( ordinary_let_rhs | value_if )
             | "(" IDENT ("," IDENT)+ ")" "=" call ";" )
set_stmt  := "set" place "=" expr ";"
expr_stmt := call ";"
atom      := literal | "move" place | place
psuffix   := "." IDENT | "^"
call      := ("musttail" | "spawn")? callee "(" ( atom_list | fieldinit_list )? ")"
infix_tail := "+" atom
truth_apply := "band" "(" atom ")"
proof_use := "use" IDENT ";"
```

```text
an example naming `swap`
```

| Construct | Owning rule |
| --- | --- |
| `ordinary_let_rhs`, written `let` | NEW-1 |
| `value_if` | NEW-1 |
| `let_stmt: "(" IDENT ("," IDENT)+ ")" "=" call ";"`, written `let` | NEW-1 |
| `set_stmt`, written `set` | NEW-1 |
| `expr_stmt` | NEW-1 |
| `literal` | NEW-1 |
| `atom: "move" place`, written `move` | NEW-1 |
| `place` | NEW-1 |
| `psuffix: "." IDENT` | NEW-1 |
| `psuffix: "^"`, written `^` | NEW-1 |
| `call` where the callee is a function | NEW-1 |
| `call` where the callee is `swap` | NEW-1 |
| `call: "musttail"`, written `musttail` | NEW-1 |
| `call: "spawn"`, written `spawn` | NEW-1 |
| `infix_tail` | NEW-1 |
| `truth_apply` | NEW-1 |
| `proof_use`, written `use` | NEW-1 |

| Production or token | Spacing |
| --- | --- |
| `let` | one space after it, as after `swap` and `Bool` |

| Type form | Copy |
| --- | --- |
| `Bool` | yes |

A rule may name the production `call` and the form `place`.
"""
FIXTURE_CORE = "\n".join(
    [CORE_HEADINGS[0], ""]
    + [line for heading in CORE_HEADINGS[1:] for line in (heading, "", "Owns.", "")]
).replace(
    "## 2. Execution model\n\nOwns.\n",
    "## 2. Execution model\n\nOwns.\n\n"
    "[NEW-1] A new rule, citing [OLD-1] and [NEW-2].\nIts body.\n" + FIXTURE_GRAMMAR +
    "Rejection: [NEW-1] at the statement, payload the place.\n\n"
    "[OLD-1] A kept rule.\nRejection: none.\n",
).replace(
    "## 6. Types and type properties\n\nOwns.\n",
    "## 6. Types and type properties\n\nOwns.\n\n" + FIXTURE_TABLE,
).replace(
    # A naming table's row and a grammar fence may name a host declaration;
    # the host module below declares tick_now.
    "## 8. Operations\n\nOwns.\n",
    "## 8. Operations\n\nOwns.\n\n"
    "| Operation | Owning rule |\n| --- | --- |\n| a call such as `tick_now(tick: t)` | GRAM-1 |\n\n"
    "```wf-ebnf GRAM-1\nhost_call = \"tick_now\" \"(\" args \")\" ;\n```\n",
)
# One host module, `std::clock`, whose record declares two opaque structs, one
# of them changing by itself, and a function with a body; OLD-5 is the appendix
# B rule that states it.
FIXTURE_RECORD = """public opaque nocopy struct Tick {
}

public opaque struct Stamp {
  value: u64;
}

public fn tick_now(tick: &Tick) -> result: Stamp writes(tick);
"""
FIXTURE_BODY = """fn tick_now(tick: &Tick) -> result: Stamp writes(tick) {
  return tick_read(tick: tick);
}
"""
FIXTURE_GRAPH = "pkg::clock: [];\npkg::collections::list: [];\n"
FIXTURE_APPENDIX = "\n".join(
    [APPENDIX_HEADINGS[0], ""]
    + [line for heading in APPENDIX_HEADINGS[1:] for line in (heading, "", "Owns.", "")]
).replace(
    "## A. Prelude\n\nOwns.\n",
    "## A. Prelude\n\nOwns.\n\n```\nopaque struct Thing<T, const n: u64> {\n  readonly len: u64;\n}\n```\n",
).replace(
    "## B. Host module interfaces\n\nOwns.\n",
    "## B. Host module interfaces\n\nOwns.\n\n"
    + "\n".join(PROPERTY_LINES + [table_line(TICK)]) + "\n\n"
    "[OLD-5] Kept in the appendix, with its module's graph row:\n\n```\npkg::clock: [];\n```\n\n"
    "`std::clock`, the record `clock/module.wfm`:\n\n```\n" + FIXTURE_RECORD + "```\n\n"
    "A call of `tick_now` reads the clock:\n\n```\n" + FIXTURE_BODY + "```\n\n"
    f"{HOST_CELLS_TABLE}\n|---|---|---|\n| `Tick` | yes | no |\n| `Stamp` | no | yes |\n\nRejection: none.\n",
)
FIXTURE_MAPS = {
    "02.tsv": [("OLD-1", "all", "keep", "OLD-1"), ("OLD-2", "all", "merge", "NEW-1"),
               ("-", "-", "new", "NEW-1"), ("OLD-4", "all", "renumber", "NEW-2"),
               ("OLD-6", "all", "keep", "OLD-6"), ("OLD-7", "1-2", "keep", "OLD-7"),
               ("OLD-7", "3-4", "merge", "NEW-1"), ("OLD-7.S1", "all", "merge", "NEW-1")],
    "06.tsv": [("-", "-", "new", "TYPE-12")],
    "B.tsv": [("OLD-5", "all", "keep", "OLD-5")],
    "retired.tsv": [("OLD-3", "all", "retire", "-")],
}
FIXTURE_MANIFEST = [
    {"id": "kept", "rules": ["OLD-1"], "expect": {"kind": "accept"}, "doc": "d"},
    {"id": "merged", "rules": ["OLD-2", "OLD-1"], "expect": {"kind": "reject", "rule": "OLD-2"}, "doc": "d"},
    {"id": "retired", "rules": ["OLD-3"], "expect": {"kind": "accept"}, "doc": "d"},
    {"id": "split", "rules": ["OLD-7"], "expect": {"kind": "accept"}, "doc": "d"},
    {"id": "subid", "rules": ["OLD-7.S1"], "expect": {"kind": "accept"}, "doc": "d"},
    {"id": "snapshot", "rules": ["OLD-3", "OLD-1"], "expect": {"kind": "accept"}, "doc": "d"},
    {"id": "replaced", "rules": ["OLD-6"], "expect": {"kind": "accept"}, "doc": "d"},
]
KEY = {"module": "main.wf", "fn": "main", "node": "0.1", "role": "OP-2", "n": 0}
PERMISSION_KEY = KEY | {"role": "PAR-2"}
FIXTURE_LEDGER = {
    "t1.jsonl": [
        {"id": "merged", "target": {"kind": "reject", "rule": "NEW-1"}, "class": "renumbered", "why": "w",
         "obligations": [{"old": KEY, "new": KEY | {"role": "NEW-1"}, "why": "w"},
                         {"old": PERMISSION_KEY, "new": PERMISSION_KEY, "why": "w"}]},
        {"id": "retired", "target": {"kind": "accept"}, "rules": ["NEW-2"], "class": "derivation-stronger", "why": "w"},
        {"id": "split", "target": {"kind": "accept"}, "rules": ["OLD-7"], "class": "renumbered", "why": "w",
         "obligations": [{"old": None, "new": KEY, "why": "w"}]},
    ],
    "t2.jsonl": [
        {"id": "fresh", "target": {"kind": "accept"}, "rules": ["OLD-6"], "class": "new-case", "why": "w"},
        {"id": "snapshot", "removed": True, "replaced_by": [], "class": "capability-retired", "why": "w"},
        {"id": "replaced", "removed": True, "replaced_by": ["fresh"], "class": "tightened", "why": "w"},
    ],
}


# The split case has an entry and a ready line, whose target is the overlay's;
# the case `waiting` has only a ready line.
FIXTURE_READY = {
    "t1.jsonl": [
        {"id": "split", "target": {"kind": "reject", "rule": "NEW-2"}, "rules": ["OLD-7", "NEW-2"],
         "class": "tightened", "why": "w", "waits": "a judgment"},
        {"id": "waiting", "target": {"kind": "accept"}, "rules": ["OLD-6"], "class": "new-case", "why": "w",
         "waits": "a grammar"},
    ],
}


def annotation(rule, reason="r"):
    return {"rule": rule, "covered_by": "tests", "reason": reason}


# Today's annotations of a kept, a split, a renumbered and a retired rule; the
# draft writes its own for the renumbered one and adds one.
FIXTURE_ANNOTATIONS = [annotation("OLD-1"), annotation("OLD-7"), annotation("OLD-2"), annotation("OLD-4"),
                       annotation("OLD-3")]
FIXTURE_NEXT_ANNOTATIONS = [annotation("NEW-2", "the draft's own"), annotation("TYPE-12", "added")]


def write_fixture(root, core=FIXTURE_CORE, appendix=FIXTURE_APPENDIX, maps=None, ledger=None,
                  ready=None, manifest=None, active=FIXTURE_ACTIVE, annotations=None, next_annotations=None):
    (root / "spec/next/rules").mkdir(parents=True)
    (root / CASES).mkdir(parents=True)
    (root / NEXT_CASES).mkdir(parents=True)
    (root / LEDGER).mkdir(parents=True)
    (root / READY).mkdir(parents=True)
    core_path, appendix_path = runner.ACTIVE_SPEC
    (root / core_path).write_text(active)
    (root / appendix_path).write_text("")
    (root / CORE).write_text(core)
    (root / APPENDIX).write_text(appendix)
    (root / LIBRARY / "clock").mkdir(parents=True)
    (root / LIBRARY / "modules.wfg").write_text(FIXTURE_GRAPH)
    (root / LIBRARY / "clock/module.wfm").write_text(FIXTURE_RECORD)
    maps = FIXTURE_MAPS if maps is None else maps
    for name in MAP_FILES:
        rows = ["\t".join(MAP_HEADER)] + ["\t".join(row + ("S1", "")) if len(row) == 4 else "\t".join(row)
                                          for row in maps.get(name, [])]
        (root / RULES / name).write_text("\n".join(rows) + "\n")
    manifest = FIXTURE_MANIFEST if manifest is None else manifest
    (root / MANIFEST).write_text("".join(json.dumps(case) + "\n" for case in manifest))
    for path, rows in ((ANNOTATIONS, FIXTURE_ANNOTATIONS if annotations is None else annotations),
                       (NEXT_ANNOTATIONS, FIXTURE_NEXT_ANNOTATIONS if next_annotations is None else next_annotations)):
        (root / path).write_text("".join(json.dumps(row) + "\n" for row in rows))
    for case in manifest:
        (root / CASES / f"{case['id']}.wf").write_text("fn main() {}\n")
    for name in ("fresh", "waiting"):
        (root / NEXT_CASES / f"{name}.wf").write_text("fn main() {}\n")
    for part, files in ((LEDGER, FIXTURE_LEDGER if ledger is None else ledger),
                        (READY, FIXTURE_READY if ready is None else ready)):
        for name, entries in files.items():
            (root / part / name).write_text(
                "".join(entry if isinstance(entry, str) else json.dumps(entry) + "\n" for entry in entries))


def with_map(name, rows):
    maps = dict(FIXTURE_MAPS)
    maps[name] = rows
    return maps


def with_02(old, new):
    """02.tsv with the row `old` replaced by `new`, or removed when `new` is None."""
    rows = FIXTURE_MAPS["02.tsv"]
    assert old in rows, old
    return with_map("02.tsv", [new if row == old else row for row in rows if new is not None or row != old])


def with_ledger(name, entries):
    ledger = dict(FIXTURE_LEDGER)
    ledger[name] = entries
    return ledger


def with_ready(entry):
    """The fixture's ready lines and one more."""
    return FIXTURE_READY | {"t2.jsonl": [entry]}


def with_entry(case_id, change=None, drop=(), files=FIXTURE_LEDGER):
    """The fixture ledger, or its ready lines when `files` is they, with one
    entry changed: `change` adds fields, `drop` removes them."""
    ledger = {}
    for name, entries in files.items():
        ledger[name] = [({k: v for k, v in entry.items() if k not in drop} | (change or {}))
                        if entry["id"] == case_id else entry for entry in entries]
    return ledger


def core_with(old, new):
    assert old in FIXTURE_CORE, old
    return FIXTURE_CORE.replace(old, new, 1)


def appendix_with(old, new):
    assert FIXTURE_APPENDIX.count(old) == 1, old
    return FIXTURE_APPENDIX.replace(old, new)


ENTRY = {"id": "kept", "target": {"kind": "accept"}, "class": "renumbered", "why": "w"}
SPLIT_1 = ("OLD-7", "1-2", "keep", "OLD-7")
SPLIT_2 = ("OLD-7", "3-4", "merge", "NEW-1")


def with_partly_retired(disposition, new):
    """OLD-7's first part with one destination and its second part retired."""
    maps = with_02(SPLIT_2, None)
    maps["02.tsv"] = [("OLD-7", "1-2", disposition, new) if row == SPLIT_1 else row for row in maps["02.tsv"]]
    return maps | {"retired.tsv": FIXTURE_MAPS["retired.tsv"] + [("OLD-7", "3-4", "retire", "-")]}


# The split case's ledger without its `rules`, for a map that settles OLD-7 or
# does not, and a ledger and ready line of the merged case, whose entry rejects
# by NEW-1 and has no obligation pair.
SPLIT_WITHOUT_RULES = with_entry("split", drop=("rules",))
MERGED_WITHOUT_PAIR = {"ledger": with_entry("merged", drop=("obligations",)), "ready": with_ready(
    {"id": "merged", "target": {"kind": "accept"}, "class": "derivation-stronger", "why": "w", "waits": "w"})}
SEMANTIC_NEW_1 = core_with("Its body.\n", "Its body.\nThis rule is judged in the semantic stage.\n")
SILENT_DIAGNOSTIC = {"kind": "reject", "diagnostics": [
    {"rule": "OLD-1", "source_ordinal": 0, "byte_start": 0, "byte_end": 1}]}
FAULTS = [
    # (a) headings
    ("a missing chapter", {"core": core_with("## 5. Modules, packages and programs\n", "")},
     "missing heading '## 5. Modules, packages and programs'"),
    ("a missing appendix", {"appendix": FIXTURE_APPENDIX.replace("## C. Worked example\n", "")},
     "missing heading '## C. Worked example'"),
    ("a misordered chapter", {"core": core_with("## 3. Lexical structure and canonical form", "## 4. Grammar and the construct table").replace(
        "## 4. Grammar and the construct table\n\nOwns.\n\n## 5.", "## 3. Lexical structure and canonical form\n\nOwns.\n\n## 5.")},
     "headings out of order"),
    # (b) rule ids and references
    ("a duplicate rule id", {"core": core_with("[OLD-1] A kept rule.\n", "[OLD-1] A kept rule.\nRejection: none.\n\n[OLD-1] Again.\n")},
     "duplicate rule definition [OLD-1]"),
    ("a reference neither defined nor reserved", {"core": core_with("Its body.", "Its body cites [GONE-1].")},
     "unresolved rule reference [GONE-1]"),
    # (c) the rule form
    ("a rule without its Rejection line", {"core": core_with("[OLD-1] A kept rule.\nRejection: none.\n", "[OLD-1] A kept rule.\n")},
     "[OLD-1] has no Rejection line"),
    ("a rule with two Rejection lines", {"core": core_with("[OLD-1] A kept rule.\n", "[OLD-1] A kept rule.\nRejection: none.\n")},
     "[OLD-1] has 2 Rejection lines"),
    ("a Rejection line that is not the rule's last", {"core": core_with("[OLD-1] A kept rule.\nRejection: none.\n",
                                                                       "[OLD-1] A kept rule.\nRejection: none.\nMore body.\n")},
     "[OLD-1]: its Rejection line is not its last line"),
    ("a malformed Rejection line", {"core": core_with("Rejection: none.", "Rejection: nothing.")},
     "malformed Rejection line 'Rejection: nothing.'"),
    ("a Rejection line naming another rule", {"core": core_with("Rejection: [NEW-1] at", "Rejection: [OLD-1] at")},
     "its Rejection line names [OLD-1], not its own rule"),
    # (d) the map; a header without the part column is tested in self_test
    ("an active rule missing from the map", {"maps": with_02(("OLD-6", "all", "keep", "OLD-6"), None)},
     "active rule OLD-6 is missing from the rule map"),
    ("a sub-id missing from the map", {"maps": with_02(("OLD-7.S1", "all", "merge", "NEW-1"), None)},
     "active rule OLD-7.S1 is missing from the rule map"),
    ("an old id that is not active", {"maps": with_map("05.tsv", [("OLD-9", "all", "merge", "NEW-1")])},
     "OLD-9 is not a rule of the active specification"),
    ("an invalid disposition", {"maps": with_map("B.tsv", [("OLD-5", "all", "kept", "OLD-5")])},
     "invalid disposition 'kept'"),
    ("a new column that does not fit its disposition", {"maps": with_map("B.tsv", [("OLD-5", "all", "keep", "NEW-5")])},
     "do not fit disposition keep"),
    ("a malformed part", {"maps": with_02(SPLIT_2, ("OLD-7", "3 to 4", "merge", "NEW-1"))},
     "malformed part '3 to 4'; write all or FIRST-LAST"),
    ("a reversed part", {"maps": with_02(SPLIT_2, ("OLD-7", "4-3", "merge", "NEW-1"))},
     "malformed part '4-3'"),
    ("a new row with a part", {"maps": with_02(("-", "-", "new", "NEW-1"), ("-", "all", "new", "NEW-1"))},
     "a new row's part is '-', not 'all'"),
    ("overlapping parts", {"maps": with_02(SPLIT_2, ("OLD-7", "2-4", "merge", "NEW-1"))},
     "parts of OLD-7 overlap at line 2"),
    ("a part beside a whole row", {"maps": with_02(SPLIT_1, ("OLD-7", "all", "keep", "OLD-7"))},
     "parts of OLD-7 overlap"),
    ("a line in no part", {"maps": with_02(SPLIT_2, ("OLD-7", "3-3", "merge", "NEW-1"))},
     "line 4 of OLD-7's block is in no part"),
    ("a part past the block's end", {"maps": with_02(SPLIT_2, ("OLD-7", "3-5", "merge", "NEW-1"))},
     "part 3-5 runs past the end of OLD-7's block of 4 lines"),
    ("an id reserved by two rows", {"maps": with_map("05.tsv", [("-", "-", "new", "NEW-2")])},
     "NEW-2 is reserved by 2 rows"),
    ("a merge receiver no row reserves", {"maps": with_02(("OLD-2", "all", "merge", "NEW-1"), ("OLD-2", "all", "merge", "NEW-7"))},
     "merge receiver NEW-7 is reserved by no keep, renumber or new row"),
    ("a reserved id that is another row's old id", {"maps": with_map("05.tsv", [("-", "-", "new", "OLD-3")])},
     "reserves OLD-3, which is another row's old id"),
    ("a retire row outside retired.tsv", {"maps": with_map("retired.tsv", []) | {"05.tsv": [("OLD-3", "all", "retire", "-")]}},
     "retire rows belong in retired.tsv"),
    # (e) rules defined against the map
    ("a defined rule no row reserves", {"core": core_with("[OLD-1] A kept rule.\nRejection: none.\n",
                                                          "[OLD-1] A kept rule.\nRejection: none.\n\n[EXTRA-1] Extra.\nRejection: none.\n")},
     "[EXTRA-1] is defined but reserved by no map row"),
    ("a rule defined in another chapter than its map file's", {"core": core_with("[OLD-1] A kept rule.\nRejection: none.\n", "").replace(
        "## 9. Functions, calls and effects\n\nOwns.\n", "## 9. Functions, calls and effects\n\nOwns.\n\n[OLD-1] A kept rule.\nRejection: none.\n")},
     "[OLD-1] is defined in part 09 but reserved in spec/next/rules/02.tsv"),
    # (g) appendix B and the host declarations
    ("a host record that differs from the library's", {"appendix": appendix_with("-> result: Stamp writes(tick);", "-> result: Stamp reads(tick);")},
     "the record of std::clock differs from lib/std/clock/module.wfm"),
    ("a host record with no graph row", {"appendix": appendix_with("```\npkg::clock: [];\n```", "```\n```")},
     "appendix B's records are ['clock'], not the graph rows' modules [] in order"),
    ("a graph row the library does not have", {"appendix": appendix_with("pkg::clock: [];\n```", "pkg::clock: [pkg::time];\n```")},
     "graph row 'pkg::clock: [pkg::time];' is not a row of lib/std/modules.wfg"),
    ("a core rule naming a host declaration", {"core": core_with("Its body.", "Its body reads `tick_now(tick: t)`.")},
     "names the host declaration `tick_now` of std::clock outside the tables and the grammar"),
    ("a core example fence naming a host declaration", {"core": core_with("Its body.\n", "Its body.\n```wf\nlet s = tick_now(tick: &t);\n```\n")},
     "names the host declaration `tick_now` of std::clock outside the tables and the grammar"),
    ("a host declaration named in a table that is not a naming table", {"core": core_with("Its body.\n", "Its body.\n\n| Kind |\n| --- |\n| `tick_now` |\n\n")},
     "names the host declaration `tick_now` of std::clock outside the tables and the grammar"),
    ("an opaque struct missing from its module's table", {"appendix": appendix_with("| `Stamp` | no | yes |\n", "")},
     "opaque struct Stamp of std::clock has no row in its table"),
    ("a body under another header", {"appendix": appendix_with("\nfn tick_now(tick: &Tick)", "\nfn tick_now(tick: Tick)")},
     "the body of tick_now has another header than std::clock's record"),
    ("a second body of one function", {"appendix": appendix_with(FIXTURE_BODY, FIXTURE_BODY + "\n" + FIXTURE_BODY)},
     "tick_now of std::clock has a second body"),
    ("a table row naming no opaque struct", {"appendix": appendix_with("| `Stamp` | no | yes |\n", "| `Stamp` | no | yes |\n| `tick_now` | no | no |\n")},
     "row `tick_now` names no opaque struct of std::clock's record"),
    ("an opaque struct with two rows", {"appendix": appendix_with("| `Stamp` | no | yes |\n", "| `Stamp` | no | yes |\n| `Stamp` | yes | no |\n")},
     "opaque struct Stamp of std::clock has a second row"),
    ("a cell other than yes or no", {"appendix": appendix_with("| `Stamp` | no | yes |", "| `Stamp` | sometimes | yes |")},
     "malformed row '| `Stamp` | sometimes | yes |'"),
    ("a settles-once cell other than yes or no", {"appendix": appendix_with("| `Stamp` | no | yes |", "| `Stamp` | no | twice |")},
     "malformed row '| `Stamp` | no | twice |'"),
    ("a host struct's row without its settles-once cell", {"appendix": appendix_with("| `Stamp` | no | yes |", "| `Stamp` | no |")},
     "malformed row '| `Stamp` | no |'"),
    ("a module without its table", {"appendix": appendix_with(f"{HOST_CELLS_TABLE}\n", "")},
     "std::clock has 0 tables"),
    # (g) the construct table against the grammar, and the names a rule may not write
    ("a statement form with no row", {"core": core_with("stmt      := let_stmt | set_stmt | expr_stmt\n",
                                                        "stmt      := let_stmt | set_stmt | expr_stmt | return_stmt\n")},
     "construct table has no row for 'return_stmt'"),
    ("a new place step with no row", {"core": core_with('psuffix   := "." IDENT | "^"\n', 'psuffix   := "." IDENT | "^" | "[" atom "]"\n')},
     "construct table has no row for 'psuffix: \"[\" atom \"]\"'"),
    ("a production the form walk needs is missing", {"core": core_with('proof_use := "use" IDENT ";"\n', "")},
     "the grammar has no production 'proof_use'"),
    ("a row whose form the grammar does not derive", {"core": core_with("| `infix_tail` | NEW-1 |\n",
                                                                         "| `infix_tail` | NEW-1 |\n| `while_stmt`, written `while` | NEW-1 |\n")},
     "construct row names no grammar form 'while_stmt'"),
    ("two rows of one form, one not saying what selects it", {"core": core_with("| `call` where the callee is `swap` |",
                                                                                "| `call`, the exchange `swap` |")},
     "rows of 'call' do not say what selects each"),
    ("a rule naming a construct", {"core": core_with("Its body.\n", "Its body names `swap`.\n")},
     "[NEW-1] names construct 'swap'"),
    ("a rule naming a type", {"core": core_with("Its body.\n", "Its body names `Bool`.\n")},
     "[NEW-1] names type 'Bool'"),
    ("a construct named in a table that is not a naming table", {"core": core_with("Its body.\n", "Its body.\n\n| Kind |\n| --- |\n| `set` |\n\n")},
     "[NEW-1] names construct 'set'"),
    # (f) the ledger
    ("a malformed ledger line", {"ledger": with_ledger("t3.jsonl", ["not json\n"])},
     "t3.jsonl:1: is not a JSON object"),
    ("a ledger line with an unknown field", {"ledger": with_ledger("t3.jsonl", [ENTRY | {"old": {"kind": "accept"}}])},
     "fields must be id, target or removed, class, why and optional replaced_by, rules and obligations"),
    ("an entry with both target and removed", {"ledger": with_entry("retired", {"removed": True, "replaced_by": []})},
     "an entry has exactly one of target and removed"),
    ("an entry with neither target nor removed", {"ledger": with_entry("split", drop=("target",))},
     "an entry has exactly one of target and removed"),
    ("a removed entry with rules", {"ledger": with_entry("replaced", {"rules": ["OLD-6"]})},
     "a removed entry is removed: true with replaced_by and no rules"),
    ("a removed entry without replaced_by", {"ledger": with_entry("replaced", drop=("replaced_by",))},
     "a removed entry is removed: true with replaced_by and no rules"),
    ("replaced_by on an entry that is not removed", {"ledger": with_entry("split", {"replaced_by": []})},
     "replaced_by belongs to a removed entry"),
    ("a class outside the closed list", {"ledger": with_ledger("t3.jsonl", [ENTRY | {"class": "other"}])},
     "unknown class 'other'"),
    ("a case id in two ledger files", {"ledger": with_ledger("t3.jsonl", [FIXTURE_LEDGER["t1.jsonl"][0]])},
     "case merged already has a ledger entry"),
    ("a ledger id that names no case", {"ledger": with_ledger("t3.jsonl", [ENTRY | {"id": "nowhere"}])},
     "case nowhere names no manifest case and no case source"),
    ("a new-case entry with a manifest case", {"ledger": with_ledger("t3.jsonl", [ENTRY | {"class": "new-case"}])},
     "new-case entry kept has a manifest case"),
    ("an entry without a manifest case that is not new-case", {"ledger": with_entry("fresh", {"class": "renumbered"})},
     "case fresh has no manifest case and is not a new-case entry"),
    ("a removed new-case entry", {"ledger": with_entry("fresh", {"removed": True, "replaced_by": []}, drop=("target", "rules"))},
     "a new-case entry is not removed"),
    ("a replacement with no new case", {"ledger": with_entry("replaced", {"replaced_by": ["kept"]})},
     "replacement kept has no new-case entry"),
    ("an empty replacement for a case citing no retiring rule", {"ledger": with_entry("replaced", {"replaced_by": [], "class": "capability-retired"})},
     "an empty replacement needs a cited rule that retires whole"),
    ("an empty replacement with another class", {"ledger": with_entry("snapshot", {"class": "tightened"})},
     "an empty replacement needs class capability-retired"),
    ("an overlaid case with no rules", {"ledger": with_entry("retired", drop=("rules",))},
     "retired: rules must be a nonempty list"),
    ("an overlaid case citing an unreserved rule", {"ledger": with_entry("merged", {"rules": ["NEW-1", "OLD-3"]})},
     "merged: unknown rules: OLD-3"),
    ("a target reject rule missing from the overlaid rules", {"ledger": with_entry("merged", {"target": {"kind": "reject", "rule": "NEW-2"}})},
     "merged: reject rule must appear in case rules"),
    ("a target diagnostic rule missing from the overlaid rules", {"ledger": with_entry("merged", {"target": {"kind": "reject", "diagnostics": [
        {"rule": "NEW-2", "source_ordinal": 0, "byte_start": 0, "byte_end": 1}]}})},
     "diagnostics[0]: reject rule must appear in case rules"),
    ("an entry for an ambiguous case without rules", {"ledger": with_entry("split", drop=("rules",))},
     "split cites OLD-7, which the map alone does not settle; the entry must give rules"),
    ("an entry citing an id that retires in part and merges in part, without rules",
     {"maps": with_partly_retired("merge", "NEW-1"), "ledger": SPLIT_WITHOUT_RULES},
     "split cites OLD-7, which the map alone does not settle; the entry must give rules"),
    ("a target by a rule that rejects nothing", {"ledger": with_entry("merged", {"target": {"kind": "reject", "rule": "OLD-1"}})},
     "merged: the target rejects by OLD-1, whose Rejection line is none"),
    ("a diagnostics target by a rule that rejects nothing", {"ledger": with_entry("merged", {"target": SILENT_DIAGNOSTIC})},
     "merged: the target rejects by OLD-1, whose Rejection line is none"),
    ("a ready line's target by a rule that rejects nothing", {"ready": with_entry(
        "waiting", {"target": {"kind": "reject", "rule": "OLD-1"}, "rules": ["OLD-1"]}, files=FIXTURE_READY)},
     "waiting: the target rejects by OLD-1, whose Rejection line is none"),
    ("a case without a line whose mapped rule rejects nothing", {"manifest": [
        case | {"expect": {"kind": "reject", "rule": "OLD-1"}} if case["id"] == "kept" else case
        for case in FIXTURE_MANIFEST]},
     "case kept needs a ledger entry or a ready line: its mapped verdict does not stand"),
    # (f) the ready lines
    ("a case that needs a line and has neither", {"ledger": FIXTURE_LEDGER | {"t1.jsonl": FIXTURE_LEDGER["t1.jsonl"][:2]},
                                                  "ready": {"t1.jsonl": FIXTURE_READY["t1.jsonl"][1:]}},
     "case split needs a ledger entry or a ready line: it cites an id the map alone does not settle"),
    ("a new case's source that no line names", {"ready": {"t1.jsonl": FIXTURE_READY["t1.jsonl"][:1]}},
     "cases/waiting: no ledger entry and no ready line names this case"),
    ("a ready line without waits", {"ready": with_entry("waiting", drop=("waits",), files=FIXTURE_READY)},
     "fields must be id, target or removed, class, why, waits and optional replaced_by, rules and obligations"),
    ("a ready line with empty waits", {"ready": with_entry("waiting", {"waits": " "}, files=FIXTURE_READY)},
     "id and why and waits must be nonempty strings"),
    ("a ledger entry with waits", {"ledger": with_entry("fresh", {"waits": "w"})},
     "fields must be id, target or removed, class, why and optional replaced_by, rules and obligations"),
    ("a case with two ready lines", {"ready": with_ready(FIXTURE_READY["t1.jsonl"][1])},
     "case waiting already has a ready line"),
    ("an entry replaced by a case only a ready line has", {"ledger": with_entry("replaced", {"replaced_by": ["waiting"]})},
     "replacement waiting has no new-case entry"),
    ("an entry and a ready line with one target", {"ready": with_entry("split", {"target": {"kind": "accept"}}, files=FIXTURE_READY)},
     "case split's ledger entry has the ready line's target; delete the ready line"),
    ("an accepting entry beside a ready line without a pair", {"ledger": with_entry("split", drop=("obligations",))},
     "case split also has a ledger entry, which must pair the obligation"),
    ("an entry rejecting in the semantic stage beside a ready line without a pair",
     MERGED_WITHOUT_PAIR | {"core": SEMANTIC_NEW_1},
     "case merged also has a ledger entry, which must pair the obligation"),
    ("an obligation pair with both ends null", {"ledger": with_entry("merged", {"obligations": [{"old": None, "new": None, "why": "w"}]})},
     "obligations[0]: old and new are both null"),
    ("an obligation pair with a field too many", {"ledger": with_entry("merged", {"obligations": [{"old": KEY, "new": None, "why": "w", "x": 1}]})},
     "obligations[0]: fields must be old, new and why"),
    ("a permission pair with a null end", {"ledger": with_entry("merged", {"obligations": [
        {"old": None, "new": PERMISSION_KEY, "why": "w"}]})},
     "obligations[0]: a permission pair needs both ends"),
    ("a permission pair with two keys", {"ledger": with_entry("merged", {"obligations": [
        {"old": PERMISSION_KEY, "new": PERMISSION_KEY | {"node": "0.2"}, "why": "w"}]})},
     "obligations[0]: a permission pair's two ends must be one key"),
] + [
    (f"an obligation key without {field}", {"ledger": with_entry("merged", {"obligations": [
        {"old": {k: v for k, v in KEY.items() if k != field}, "new": KEY, "why": "w"}]})},
     f"obligations[0].old: key lacks {field}")
    for field in KEY_FIELDS
] + [
    ("an obligation key whose n is not an integer", {"ledger": with_entry("merged", {"obligations": [
        {"old": KEY, "new": KEY | {"n": "0"}, "why": "w"}]})},
     "obligations[0].new: n must be a nonnegative integer"),
    # (g) the type property table
    ("the skeleton's ten-column header", {"core": core_with(PROPERTY_LINES[0], table_line(
        ["Type form", "Copy", "Drop", "`==`", "Placement", "Subscript (slot map injective; contiguous)", "Measures",
         "Release does work", "Changes by itself", "Layout ceiling", "Reference origin"]))},
     "the type property table's header must be: Type form | Parts | Copy"),
    ("no type property table in chapter 6", {"core": core_with(PROPERTY_LINES[0], table_line(["Kind"] + PROPERTY_HEADER[1:]))},
     "chapter 6 has no type property table"),
    ("no table of values in TYPE-12", {"core": core_with(table_line(VALUES_HEADER), table_line(["Column", "Value", "Gloss"]))},
     "[TYPE-12] holds no table of values"),
    ("a short row", {"core": core_with(table_line(THING), table_line(THING[:-1]))},
     "the row has 14 cells; the header has 15"),
    ("a cell value the table of values lacks", {"core": core_with(table_line(THING), table_line(THING[:6] + ["stacked"] + THING[7:]))},
     "'stacked' is no value the table of values gives column 'Storage'"),
    ("a cell value the table of values gives another column", {"core": core_with(table_line(THING), table_line(THING[:3] + ["any"] + THING[4:]))},
     "'any' is no value the table of values gives column 'Drop'"),
    ("an appendix B cell value the table of values lacks", {"appendix": appendix_with(table_line(TICK), table_line(TICK[:10] + ["sometimes"] + TICK[11:]))},
     "'sometimes' is no value the table of values gives column 'Changes by itself'"),
    ("a settles-once value the table of values lacks", {"core": core_with(table_line(THING), table_line(THING[:11] + ["twice"] + THING[12:]))},
     "'twice' is no value the table of values gives column 'Settles once'"),
    ("a column with no value", {"core": core_with(VALUE_LINES[-1] + "\n", "")},
     "the table of values gives column 'Reference origin' no value"),
    ("a value for no column", {"core": core_with(VALUE_LINES[0], VALUE_LINES[0] + "\n" + table_line(["Colour", "`red`", "red"]))},
     "'Colour' is no column of the type property table"),
    ("a value not in backticks", {"core": core_with(VALUE_LINES[0], VALUE_LINES[0] + "\n" + table_line(["Parts", "fields owned", "its fields"]))},
     "the value 'fields owned' is not written in backticks"),
    ("a type form in two rows", {"core": core_with(table_line(CLASS), table_line(CLASS) + "\n" + table_line(THING))},
     "the type form `Thing<T>` is also in the row at"),
    ("a fieldless host struct no row names, the class row present", {"appendix": appendix_with(
        "public opaque struct Stamp", "public opaque nodrop struct Gadget {\n}\n\npublic opaque struct Stamp")},
     "the fieldless opaque struct Gadget that appendix B declares is named by no row of the type property table"),
    ("a prelude struct with fields no row names", {"appendix": appendix_with(
        "opaque struct Thing<T", "opaque nocopy struct Gizmo<T> {\n  inner: T;\n}\n\nopaque struct Thing<T")},
     "the opaque struct Gizmo that appendix A declares is named by no row of the type property table"),
    ("a chapter 6 rule naming a type a row names", {"core": core_with(
        "[TYPE-12] Every type form has one row.", "[TYPE-12] Every type form has one row, as `Thing<T>` does.")},
     "[TYPE-12] names the type Thing, which a row of the type property table names, outside a table"),
    ("a chapter 6 rule naming a host type a row of appendix B names", {"core": core_with(
        "Rejection: none.\n\n## 7.", "A tick is a Tick.\nRejection: none.\n\n## 7.")},
     "[TYPE-12] names the type Tick"),
    ("a chapter 6 rule naming a lowercase type a row names, in inline code", {"core": core_with(
        "[TYPE-12] Every type form has one row.", "[TYPE-12] Every type form has one row, as `word` does.")},
     "[TYPE-12] names the type word, which a row of the type property table names, outside a table"),
    # (h) the coverage annotations
    ("an annotation of a rule that splits without keeping its id",
     {"maps": with_02(("OLD-7", "1-2", "keep", "OLD-7"), ("OLD-7", "1-2", "merge", "OLD-6")),
      "ledger": with_entry("split", {"rules": ["OLD-6"]}),
      "ready": with_entry("split", {"rules": ["NEW-2"]}, files=FIXTURE_READY)},
     "OLD-7 goes to OLD-6, NEW-1: write the annotation"),
    ("two annotations that become one rule's",
     {"annotations": [annotation("OLD-2"), annotation("OLD-7.S1")]}, "OLD-2 and OLD-7.S1 both become NEW-1"),
    ("a draft annotation of an unknown rule", {"next_annotations": [annotation("NEW-9")]},
     "NEW-9: the draft neither defines nor reserves this rule"),
    ("a draft annotation without a reason", {"next_annotations": [annotation("NEW-2", "")]},
     "NEW-2: fields must be rule, covered_by and reason, each nonempty"),
    ("a rule the draft annotates twice", {"next_annotations": [annotation("NEW-2"), annotation("NEW-2")]},
     "NEW-2: annotated twice"),
]


def self_test():
    failures = []
    with tempfile.TemporaryDirectory() as scratch:
        root = Path(scratch) / "good"
        write_fixture(root)
        errors, summary = check(root)
        if errors:
            failures.append("the good fixture fails: " + "; ".join(errors))
        elif ("cover 8 rule blocks (7 rules, 1 sub-ids)" not in summary or "6 ledger entries" not in summary
              or "2 ready lines; 0 manifest cases owe" not in summary):
            failures.append(f"the good fixture's summary is wrong: {summary}")
        elif not summary.endswith("; 5 annotations; 1 draft rules covered by neither a case nor an annotation: OLD-5"):
            failures.append(f"the good fixture's coverage is wrong: {summary}")
        # The annotations of the good fixture: kept, split with its own id,
        # merged, replaced by the draft's line, dropped with its retired rule,
        # and added.
        _, _, draft = checked(root)
        found = {row["rule"]: row["reason"] for row in overlaid_annotations(root, draft)[0]}
        if found != {"OLD-1": "r", "OLD-7": "r", "NEW-1": "r", "NEW-2": "the draft's own", "TYPE-12": "added"}:
            failures.append(f"the overlaid annotations are wrong: {found}")
        # A rule that no line covers is named, and fails nothing; a line of the
        # draft settles an annotation whose rule keeps no id of its own.
        for name, arguments, ending in (
                ("an uncovered rule", {"next_annotations": FIXTURE_NEXT_ANNOTATIONS[:1]},
                 "2 draft rules covered by neither a case nor an annotation: OLD-5 TYPE-12"),
                ("a split settled by the draft's line",
                 {"annotations": [annotation("OLD-7")], "next_annotations": [annotation("NEW-1"), annotation("TYPE-12")],
                  "maps": with_02(("OLD-7", "1-2", "keep", "OLD-7"), ("OLD-7", "1-2", "merge", "OLD-6")),
                  "ledger": with_entry("split", {"rules": ["OLD-6"]}),
                  "ready": with_entry("split", {"rules": ["NEW-2"]}, files=FIXTURE_READY)},
                 "2 annotations; 1 draft rules covered by neither a case nor an annotation: OLD-5")):
            root = Path(scratch) / name.replace(" ", "-")
            write_fixture(root, **arguments)
            errors, summary = check(root)
            if errors or not summary.endswith(ending):
                failures.append(f"{name}: got {errors} {summary}")
        for number, (fault, arguments, message) in enumerate(FAULTS):
            root = Path(scratch) / f"fault-{number}"
            write_fixture(root, **arguments)
            errors, _ = check(root)
            if not any(message in error for error in errors):
                failures.append(f"{fault}: expected a failure naming '{message}', got {errors}")
        # A host record whose effect row differs from the library's in the
        # order of its entries alone, which the draft's EFF-1 reorders.
        root = Path(scratch) / "entry-order"
        write_fixture(root)
        for path, row in ((LIBRARY / "clock/module.wfm", "writes(tick.b), writes(tick.a);"),
                          (APPENDIX, "writes(tick.a), writes(tick.b);")):
            text = (root / path).read_text()
            text = text.replace("writes(tick) {", row.replace(";", " {"))
            (root / path).write_text(text.replace("writes(tick);", row))
        errors, _ = check(root)
        if errors:
            failures.append(f"a host record with its effect entries reordered: got {errors}")
        # A map file with the header of the map before parts.
        root = Path(scratch) / "old-header"
        write_fixture(root)
        (root / RULES / "B.tsv").write_text("old\tdisposition\tnew\titem\tnote\nOLD-5\tkeep\tOLD-5\tS1\t\n")
        errors, _ = check(root)
        if not any("B.tsv:1: header must be: old part disposition new item note" in e for e in errors):
            failures.append(f"a header without the part column: got {errors}")
        # Fixtures that pass: a rejection judged before any obligation exists
        # beside a ready line without a pair; an id that retires in part and
        # keeps itself, which the map settles; a ready line that a case only a
        # ready line has replaces.
        for number, (name, arguments) in enumerate((
                ("a rejection with no obligation beside a ready line", MERGED_WITHOUT_PAIR),
                ("an id that retires in part and keeps itself",
                 {"maps": with_partly_retired("keep", "OLD-7"), "ledger": SPLIT_WITHOUT_RULES}),
                ("a ready line replaced by a waiting case", {"ready": with_ready(
                    {"id": "kept", "removed": True, "replaced_by": ["waiting"], "class": "tightened", "why": "w",
                     "waits": "w"})}))):
            root = Path(scratch) / f"passes-{number}"
            write_fixture(root, **arguments)
            errors, _ = check(root)
            if errors:
                failures.append(f"{name}: expected no failure, got {errors}")
        # Without lines the merged, retired and split cases need one, split
        # because OLD-7 has two destinations, and no line names the new cases;
        # the sub-id case maps by its own row.
        root = Path(scratch) / "owed"
        write_fixture(root, ledger={}, ready={})
        errors, _ = check(root)
        unmet = [re.search(r"case (\w+) needs|/(\w+): no ledger entry", error) for error in errors]
        if [found and (found[1] or found[2]) for found in unmet] != ["fresh", "waiting", "merged", "retired", "split"]:
            failures.append(f"the cases without a line are wrong: {errors}")
        # A case whose verdict only a ready line gives is counted as owing.
        root = Path(scratch) / "waits"
        write_fixture(root, ledger=FIXTURE_LEDGER | {"t1.jsonl": FIXTURE_LEDGER["t1.jsonl"][:2]})
        errors, summary = check(root)
        if errors or "1 manifest cases owe a ledger entry and wait in a ready line, 1 of them" not in (summary or ""):
            failures.append(f"the count of cases that wait is wrong: {errors} {summary}")
        routes = destinations([(None, None, old, None, d, new) for rows in FIXTURE_MAPS.values()
                               for old, _, d, new in rows])
        if mapped_rules(["OLD-7", "OLD-1"], routes) != (["OLD-1"], ["OLD-7"]):
            failures.append("a case citing a split rule is spread over its destinations")
        if mapped_rules(["OLD-7.S1", "OLD-3"], routes) != (["NEW-1"], []):
            failures.append("a sub-id does not map by its own row, or a retired rule is kept")
        mapped = rejections({"kind": "reject", "diagnostics": [
            {"rule": "OLD-7", "source_ordinal": 0, "byte_start": 4}, {"rule": "OLD-2", "source_ordinal": 1,
                                                                       "byte_start": 9}]}, routes)
        if mapped != [{"rules": ["OLD-7", "NEW-1"], "source_ordinal": 0, "byte_start": 4},
                      {"rules": ["NEW-1"], "source_ordinal": 1, "byte_start": 9}]:
            failures.append(f"a diagnostics expectation's rejections are wrong: {mapped}")
        # The overlay without the ledger: the split case is owed and names
        # both destinations, and a mapped case is neither.
        root = Path(scratch) / "owed"
        _, _, draft = checked(root)
        lines = {line["id"]: line for line in overlay(root, draft)}
        split = lines.get("split", {})
        if (not split.get("owed") or split.get("destinations") != {"OLD-7": ["OLD-7", "NEW-1"]}
                or split.get("source") != f"{CASES}/split.wf"):
            failures.append(f"the overlay of an owed split case is wrong: {split}")
        if lines.get("kept", {}).get("owed") or lines.get("kept", {}).get("destinations"):
            failures.append(f"the overlay of a mapped case is wrong: {lines.get('kept')}")
        # The overlay of the good fixture: an entry's target and rules
        # replace the case's own, a ready line's replace the entry's, a removed
        # case has no line, and each new case has one.
        root = Path(scratch) / "overlay"
        write_fixture(root)
        _, _, draft = checked(root)
        rows = {row["id"]: row for row in overlay(root, draft)}
        cases, fresh = str(CASES), str(NEXT_CASES)
        accept, owes, none, mapped_none = {"kind": "accept"}, False, [], {}
        expected = {
            "kept": {"id": "kept", "source": f"{cases}/kept.wf", "expect": accept, "rules": ["OLD-1"],
                     "owed": owes, "destinations": mapped_none, "rejections": none},
            "merged": {"id": "merged", "source": f"{cases}/merged.wf",
                       "expect": {"kind": "reject", "rule": "NEW-1"}, "rules": ["NEW-1", "OLD-1"], "owed": owes,
                       "destinations": mapped_none,
                       "rejections": [{"rules": ["NEW-1"], "source_ordinal": None, "byte_start": None}]},
            "retired": {"id": "retired", "source": f"{cases}/retired.wf", "expect": accept, "rules": ["NEW-2"],
                        "owed": owes, "destinations": mapped_none, "rejections": none},
            "split": {"id": "split", "source": f"{cases}/split.wf",
                      "expect": {"kind": "reject", "rule": "NEW-2"}, "rules": ["OLD-7", "NEW-2"],
                      "owed": owes, "destinations": {"OLD-7": ["OLD-7", "NEW-1"]},
                      "rejections": [{"rules": ["NEW-2"], "source_ordinal": None, "byte_start": None}]},
            "subid": {"id": "subid", "source": f"{cases}/subid.wf", "expect": accept, "rules": ["NEW-1"],
                      "owed": owes, "destinations": mapped_none, "rejections": none},
            "fresh": {"id": "fresh", "source": f"{fresh}/fresh.wf", "expect": accept, "rules": ["OLD-6"],
                      "owed": owes, "destinations": mapped_none, "rejections": none},
            "waiting": {"id": "waiting", "source": f"{fresh}/waiting.wf", "expect": accept, "rules": ["OLD-6"],
                        "owed": owes, "destinations": mapped_none, "rejections": none},
        }
        if rows != expected:
            failures.append(f"the overlay is wrong: {rows} against {expected}")
        shutil.rmtree(scratch, ignore_errors=True)
    for failure in failures:
        print(f"spec-next self-test: {failure}", file=sys.stderr)
    if failures:
        raise SystemExit(1)
    print(f"spec-next self-test: the good fixture passes and {len(FAULTS) + 1} faults fail as named")


def main():
    if sys.argv[1:] == ["--self-test"]:
        self_test()
        return
    if len(sys.argv) == 3 and sys.argv[1] in ("--overlay", "--annotations"):
        errors, _, draft = checked(ROOT)
        for error in errors:
            print(f"spec-next: {error}", file=sys.stderr)
        if errors:
            raise SystemExit(1)
        lines = overlay(ROOT, draft) if sys.argv[1] == "--overlay" else overlaid_annotations(ROOT, draft)[0]
        Path(sys.argv[2]).write_text("".join(json.dumps(line, sort_keys=True) + "\n" for line in lines))
        return
    if sys.argv[1:]:
        raise SystemExit("usage: check-spec-next.py [--self-test | --overlay FILE | --annotations FILE]")
    errors, summary = check(ROOT)
    for error in errors:
        print(f"spec-next: {error}", file=sys.stderr)
    if errors:
        raise SystemExit(1)
    print(summary)


if __name__ == "__main__":
    main()
