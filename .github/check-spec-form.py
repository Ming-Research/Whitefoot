#!/usr/bin/env python3
"""Check the kernel rules, tables, grammar and host records.

The conformance runner checks definitions, references and case coverage.
Here we also check that no case rejects by a rule with no rejection.
--self-test checks the good fixture and the reason each bad fixture fails.
"""

from pathlib import Path
import re
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tests" / "conformance"))
import runner  # noqa: E402

CORE, APPENDIX = runner.ACTIVE_SPEC
LIBRARY = Path("lib/std")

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
# A rule id as proof/Coverage.lean's validId reads it: capitals and digits, a
# hyphen, then a digit followed by letters, digits and dots (OP-2, ENT-4.OT).
RULE = re.compile(r"[A-Z][A-Z0-9]*-[0-9][A-Za-z0-9.]*")
REJECTION = re.compile(r"^Rejection: (?:none|\[([^\]]+)\] at .+, payload .+)\.$")
# The type property table: its header, the
# rule whose block holds it and its table of values, and where its rows are.
PROPERTY_HEADER = [
    "Type form", "Parts", "Copy", "Drop", "`==`", "Placement", "Storage",
    "Subscript (slot map injective; contiguous)", "Measures", "Release does work",
    "Settles once", "Shared access (shared handle; one-word cell; host handle)", "Layout ceiling",
    "Reference origin",
]
VALUES_HEADER = ["Column", "Value", "Meaning"]
TABLE_RULE = "TYPE-12"
TYPE_CHAPTER, PRELUDE, HOST_MODULES = "06", "A", "B"
OPAQUE_FIELDS = re.compile(r"^[ \t]*(?:public[ \t]+)?opaque[ \t]+(?:(?:nocopy|nodrop)[ \t]+)?struct[ \t]+"
                    r"([A-Za-z_][A-Za-z0-9_]*)[^{]*\{([^}]*)\}", re.M)
# Appendix B's form: a host module's marker line, its
# record's declarations, and the header of its table of opaque structs.
MARKER = re.compile(r"^`std::([a-z_]+)`, the record `([a-z_]+)/module\.wfm`:$")
DECLARATION = re.compile(r"^(?:public )?(?:(?:opaque|nocopy|nodrop) )*(?:struct|enum|fn) ([A-Za-z_][A-Za-z_0-9]*)")
OPAQUE = re.compile(r"^(?:public )?opaque (?:(?:nocopy|nodrop) )*struct ([A-Za-z_][A-Za-z_0-9]*)")
HOST_CELLS_TABLE = "| Opaque struct | Settles once |"
# The opening of a grammar fence, whose info string the grammar generator reads
# (compiler/src/syntax/grammar/generator/ebnf.rs).
GRAMMAR_FENCE = "```wf-ebnf"
# The construct forms: the alternatives of the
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
    number, counted lines), its chapter the number or letter of the `##` heading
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
    """The type property table's form: its header, the table of values its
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


def target_rules(expect):
    """The rules a reject EXPECT names, each once, in order."""
    if not isinstance(expect, dict) or expect.get("kind") != "reject":
        return []
    named = expect.get("diagnostics")
    rules = [item.get("rule") for item in named if isinstance(item, dict)] if named else [expect.get("rule")]
    return list(dict.fromkeys(rules))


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


def host_errors(root, core, appendix):
    """Appendix B against the library, and the core against appendix B.

    Appendix B's first fence is the host modules' graph rows, each a row of
    lib/std/modules.wfg. Each module of those rows, in their order, has its
    marker line, then its record's fence, which equals its lib/std record
    exactly, then a table with one row per opaque struct the record declares.
    A further fence that begins with a function gives bodies: the header of
    each is that of a function the record declares, which has one body.
    PROG-3 names the two process types by their complete paths. Other
    references to host declarations in the core are confined to rows of the
    naming tables name_errors exempts and grammar fences.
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
            if record[1] != expected:
                errors.append(f"{where(record[0])}: the record of std::{module} differs from {path}")
        headers = dict(re.findall(r'^public (fn ([a-z_0-9]+)\b.*?)(?: doc ".*")?;$', record[1], re.M))
        headers = {name: header for header, name in headers.items()}
        bodies = set()
        for opening, text in fences:
            if not (record[0] < opening < stop and text.startswith("fn ")):
                continue
            for line in text.splitlines():
                body = re.match(r"(fn ([a-z_0-9]+)\b.*) \{$", line)
                if body and headers.get(body[2]) != body[1]:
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
            if len(cells) != 2 or not name or cells[1] not in {"yes", "no"}:
                errors.append(f"{label}: malformed row '{row}'; write | `Name` | yes | or | `Name` | no |")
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
        if opening is None and line.startswith("[PROG-3] "):
            # The process signature cites types whose declarations stay in appendix B.
            code = [span for span in code if span not in
                    {"std::process::Inputs", "std::process::ExitStatus"}]
        for word in (word for span in code for word in re.findall(r"[A-Za-z_][A-Za-z_0-9]*", span)):
            if word in declared:
                errors.append(f"{CORE}:{number}: names the host declaration `{word}` of std::{declared[word]} "
                              "outside the tables and the grammar; appendix B states it")
    return errors, len(markers)



def check(root, cases):
    """Every fault found, and a summary when there is none."""
    errors = []
    texts = {}
    for path, expected in ((CORE, CORE_HEADINGS), (APPENDIX, APPENDIX_HEADINGS)):
        if not (root / path).is_file():
            errors.append(f"{path}: missing")
            continue
        texts[path] = (root / path).read_text()
        errors += headings(str(path), texts[path], expected)
    if len(texts) != 2:
        return errors, None

    core, appendix = texts[CORE], texts[APPENDIX]
    core_lines = core.count("\n") + (0 if core.endswith("\n") else 1)
    try:
        runner.specification_rules(runner.active_spec_text(root))
    except ValueError as error:
        def located(match):
            number = int(match[1])
            path, number = (CORE, number) if number <= core_lines else (APPENDIX, number - core_lines)
            return f"{path}:{number}"
        errors.append(re.sub(r"specification line ([0-9]+)", located, str(error)))

    written, silent = 0, set()
    for path in (CORE, APPENDIX):
        blocks = blocks_of(texts[path])
        written += len(blocks)
        silent |= {rule for rule, _, _, lines in blocks if lines[-1] == "Rejection: none."}
        errors += form_errors(str(path), blocks)
    for case in cases:
        for rule in target_rules(case["expect"]):
            if rule in silent:
                errors.append(f"{case['id']}: rejects by {rule}, whose Rejection line is none")

    table, property_rows = table_errors(core, appendix)
    errors += table

    hosts, records = host_errors(root, core, appendix)
    errors += hosts

    constructs, vocabulary = construct_errors(core)
    errors += constructs
    errors += name_errors(core, vocabulary)

    return errors, (f"spec-form: {written} rule blocks, {property_rows} type property rows, "
                    f"{records} host module records equal to {LIBRARY}")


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
    ("Release does work", "parts"), ("Settles once", "yes"), ("Settles once", "no"), ("Settles once", "by host table"),
    (PROPERTY_HEADER[11], "none"), (PROPERTY_HEADER[11], "host handle"),
    ("Layout ceiling", "(N, N)"), ("Reference origin", "none"),
]
# A meaning may name a type, as the value `elements owned` does here.
MEANINGS = {("Parts", "elements owned"): "Each index step selects an element, as of a `Thing<T>`."}
VALUE_LINES = [table_line([column, f"`{value}`", MEANINGS.get((column, value), "its meaning")])
               for column, value in FIXTURE_VALUES]
THING_N = ["`Thing<T, N>`", "elements owned", "by parts", "by parts", "by parts", "any", "inline",
           "offset; injective", "len exact", "parts", "no", "none", "(8, 8)", "none"]
THING = ["`Thing<T>`", "elements owned", "by parts", "by parts", "no", "cell content", "inline",
         "offset; injective", "len exact", "parts", "no", "none", "(16, 8)", "none"]
CLASS = ["a fieldless opaque struct that no row names", "none", "by parts", "by parts", "by parts",
         "any", "inline", "none", "none", "no", "by host table", "none", "(32, 16)", "none"]
TICK = ["`std::clock::Tick`", "none", "by parts", "by parts", "by parts", "any",
          "inline", "none", "none", "no", "by host table", "host handle", "(32, 16)", "none"]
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
    "[NEW-1] A new rule, citing [OLD-1].\nIts body.\n" + FIXTURE_GRAMMAR +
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
    f"{HOST_CELLS_TABLE}\n|---|---|\n| `Tick` | no |\n| `Stamp` | yes |\n\nRejection: none.\n",
)


def write_fixture(root, core=FIXTURE_CORE, appendix=FIXTURE_APPENDIX):
    (root / CORE).write_text(core)
    (root / APPENDIX).write_text(appendix)


def core_with(old, new):
    assert old in FIXTURE_CORE, old
    return FIXTURE_CORE.replace(old, new, 1)


def appendix_with(old, new):
    assert FIXTURE_APPENDIX.count(old) == 1, old
    return FIXTURE_APPENDIX.replace(old, new)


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
    ("a reference without a definition", {"core": core_with("Its body.", "Its body cites [GONE-1].")},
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
    # (g) appendix B and the host declarations
    ("a host record that differs from the library's", {"appendix": appendix_with("-> result: Stamp writes(tick);", "-> result: Stamp reads(tick);")},
     "the record of std::clock differs from lib/std/clock/module.wfm"),
    ("a host record with no graph row", {"appendix": appendix_with("```\npkg::clock: [];\n```", "```\n```")},
     "appendix B's records are ['clock'], not the graph rows' modules [] in order"),
    ("a graph row the library does not have", {"appendix": appendix_with("pkg::clock: [];\n```", "pkg::clock: [pkg::time];\n```")},
     "graph row 'pkg::clock: [pkg::time];' is not a row of lib/std/modules.wfg"),
    ("an entry rule naming another host declaration",
     {"core": core_with("[NEW-1] A new rule", "[PROG-3] A rule naming `std::clock::tick_now`")},
     "names the host declaration `tick_now` of std::clock outside the tables and the grammar"),
    ("a core rule naming a host declaration", {"core": core_with("Its body.", "Its body reads `tick_now(tick: t)`.")},
     "names the host declaration `tick_now` of std::clock outside the tables and the grammar"),
    ("a core example fence naming a host declaration", {"core": core_with("Its body.\n", "Its body.\n```wf\nlet s = tick_now(tick: &t);\n```\n")},
     "names the host declaration `tick_now` of std::clock outside the tables and the grammar"),
    ("a host declaration named in a table that is not a naming table", {"core": core_with("Its body.\n", "Its body.\n\n| Kind |\n| --- |\n| `tick_now` |\n\n")},
     "names the host declaration `tick_now` of std::clock outside the tables and the grammar"),
    ("an opaque struct missing from its module's table", {"appendix": appendix_with("| `Stamp` | yes |\n", "")},
     "opaque struct Stamp of std::clock has no row in its table"),
    ("a body under another header", {"appendix": appendix_with("\nfn tick_now(tick: &Tick)", "\nfn tick_now(tick: Tick)")},
     "the body of tick_now has another header than std::clock's record"),
    ("a second body of one function", {"appendix": appendix_with(FIXTURE_BODY, FIXTURE_BODY + "\n" + FIXTURE_BODY)},
     "tick_now of std::clock has a second body"),
    ("a table row naming no opaque struct", {"appendix": appendix_with("| `Stamp` | yes |\n", "| `Stamp` | yes |\n| `tick_now` | no |\n")},
     "row `tick_now` names no opaque struct of std::clock's record"),
    ("an opaque struct with two rows", {"appendix": appendix_with("| `Stamp` | yes |\n", "| `Stamp` | yes |\n| `Stamp` | no |\n")},
     "opaque struct Stamp of std::clock has a second row"),
    ("a settles-once cell other than yes or no", {"appendix": appendix_with("| `Stamp` | yes |", "| `Stamp` | twice |")},
     "malformed row '| `Stamp` | twice |'"),
    ("a host struct's row without its settles-once cell", {"appendix": appendix_with("| `Stamp` | yes |", "| `Stamp` |")},
     "malformed row '| `Stamp` |'"),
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
    # (g) the type property table
    ("the skeleton's ten-column header", {"core": core_with(PROPERTY_LINES[0], table_line(
        ["Type form", "Copy", "Drop", "`==`", "Placement", "Subscript (slot map injective; contiguous)", "Measures",
         "Release does work", "Layout ceiling", "Reference origin"]))},
     "the type property table's header must be: Type form | Parts | Copy"),
    ("no type property table in chapter 6", {"core": core_with(PROPERTY_LINES[0], table_line(["Kind"] + PROPERTY_HEADER[1:]))},
     "chapter 6 has no type property table"),
    ("no table of values in TYPE-12", {"core": core_with(table_line(VALUES_HEADER), table_line(["Column", "Value", "Gloss"]))},
     "[TYPE-12] holds no table of values"),
    ("a short row", {"core": core_with(table_line(THING), table_line(THING[:-1]))},
     "the row has 13 cells; the header has 14"),
    ("a cell value the table of values lacks", {"core": core_with(table_line(THING), table_line(THING[:6] + ["stacked"] + THING[7:]))},
     "'stacked' is no value the table of values gives column 'Storage'"),
    ("a cell value the table of values gives another column", {"core": core_with(table_line(THING), table_line(THING[:3] + ["any"] + THING[4:]))},
     "'any' is no value the table of values gives column 'Drop'"),
    ("an appendix B cell value the table of values lacks", {"appendix": appendix_with(table_line(TICK), table_line(TICK[:10] + ["sometimes"] + TICK[11:]))},
     "'sometimes' is no value the table of values gives column 'Settles once'"),
    ("a settles-once value the table of values lacks", {"core": core_with(table_line(THING), table_line(THING[:10] + ["twice"] + THING[11:]))},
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
    ("a single rejection by a silent rule", {"expect": {"kind": "reject", "rule": "OLD-1"}},
     "rejects by OLD-1, whose Rejection line is none"),
    ("a silent rule among several diagnostics",
     {"expect": {"kind": "reject", "diagnostics": [{"rule": "NEW-1"}, {"rule": "OLD-1"}]}},
     "rejects by OLD-1, whose Rejection line is none"),
]


def self_test():
    failures = []
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        (root / CORE.parent).mkdir(parents=True)
        (root / LIBRARY / "clock").mkdir(parents=True)
        (root / LIBRARY / "modules.wfg").write_text(FIXTURE_GRAPH)
        (root / LIBRARY / "clock/module.wfm").write_text(FIXTURE_RECORD)
        write_fixture(root)
        errors, _ = check(root, [{"id": "test", "expect": {"kind": "reject", "rule": "NEW-1"}}])
        failures.extend(f"good fixture: {error}" for error in errors)
        for name, changes, message in FAULTS:
            args = dict(changes)
            expect = args.pop("expect", {"kind": "accept"})
            write_fixture(root, **args)
            errors, _ = check(root, [{"id": "test", "expect": expect}])
            if not any(message in error for error in errors):
                failures.append(f"{name}: expected {message}, got {errors}")
    for failure in failures:
        print(f"spec-form self-test: {failure}", file=sys.stderr)
    if failures:
        raise SystemExit(1)
    print(f"spec-form self-test: the good fixture passes and {len(FAULTS)} faults fail as named")


def main():
    if sys.argv[1:] == ["--self-test"]:
        self_test()
        return
    if sys.argv[1:]:
        raise SystemExit("usage: check-spec-form.py [--self-test]")
    cases, _ = runner.load_manifest()
    errors, summary = check(ROOT, cases)
    for error in errors:
        print(f"spec-form: {error}", file=sys.stderr)
    if errors:
        raise SystemExit(1)
    print(summary)


if __name__ == "__main__":
    main()
