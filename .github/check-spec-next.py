#!/usr/bin/env python3
"""Hold the form of the draft specification, its rule map and its verdict ledger.

spec/next/README.md defines every format this reads; the redesigned
specification is drafted there and has no authority until the switch. The
check reads spec/next/kernel-spec.md, spec/next/kernel-appendix.md,
spec/next/rules/*.tsv, tests/conformance/next/ and, for the rule ids and cases
of today, spec/kernel-spec.md and tests/conformance/manifest.jsonl. It runs no
compiler. Rule ids, reference resolution and a case's verdict are judged by the
conformance runner's own functions, so this states none of them a second time.

`--self-test` builds a small repository in a temporary directory, requires the
check to pass on it, and requires each fault the check protects against to
fail it with the message that names the fault.
"""

from pathlib import Path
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
NEXT_CASES = Path("tests/conformance/next/cases")
MANIFEST = Path("tests/conformance/manifest.jsonl")
CASES = Path("tests/conformance/cases")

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
MAP_HEADER = ["old", "disposition", "new", "item", "note"]
DISPOSITIONS = {"keep", "merge", "renumber", "retire", "new"}
RESERVING = {"keep", "renumber", "new"}
ITEMS = {f"S{n}" for n in range(1, 12)}
CLASSES = {
    "rule-id-only", "move-keeps-facts", "relation-shape-widened",
    "derivation-stronger", "property-cell", "now-redundant", "over-ceiling",
    "new-case",
}
LEDGER_FIELDS = {"id", "target", "class", "why"}
BASE_ID = re.compile(r"[A-Z]+-[0-9]+[a-z]?")
DEFINITION = re.compile(rf"^\[({runner.RULE_ID})\]")
BASE_DEFINITION = re.compile(r"^\[([A-Z]+-[0-9]+[a-z]?)\]")
REJECTION = re.compile(r"^Rejection: (?:none|\[([^\]]+)\] at .+, payload .+)\.$")


def headings(label, text, expected):
    """The `#` and `##` lines are exactly the expected ones, in order."""
    found = [line for line in text.splitlines() if re.match(r"^##? ", line)]
    errors = [f"{label}: missing heading '{h}'" for h in expected if h not in found]
    errors += [f"{label}: unexpected heading '{h}'" for h in found if h not in expected]
    if not errors and found != expected:
        errors.append(f"{label}: headings out of order: {found}")
    return errors


def rule_blocks(label, text):
    """Yield (id, part, lines) for each base rule, and the errors of its form."""
    part, rule, start, block, errors = None, None, 0, [], []
    blocks = []

    def close():
        if rule is not None:
            blocks.append((rule, rule_part, start, block))

    rule_part = None
    for number, line in enumerate(text.splitlines(), 1):
        if line.startswith("#"):
            close()
            rule, block = None, []
            chapter = re.match(r"^## ([0-9]+|[A-C])\. ", line)
            if chapter:
                part = chapter[1] if chapter[1].isalpha() else f"{int(chapter[1]):02d}"
            continue
        definition = BASE_DEFINITION.match(line)
        if definition:
            close()
            rule, rule_part, start, block = definition[1], part, number, []
        if rule is not None:
            block.append(line)
    close()
    for rule, rule_part, start, block in blocks:
        where = f"{label}:{start}: [{rule}]"
        lines = [line for line in block if line.strip()]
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
    return [(rule, rule_part) for rule, rule_part, _, _ in blocks], errors


def read_map(root):
    """Rows (file, line, old, disposition, new, item) and the map's form errors."""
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
            old, disposition, new, item, _ = fields
            if disposition not in DISPOSITIONS:
                errors.append(f"{where}: invalid disposition '{disposition}'")
                continue
            fits = {
                "keep": BASE_ID.fullmatch(old) and new == old,
                "renumber": BASE_ID.fullmatch(old) and BASE_ID.fullmatch(new) and new != old,
                "merge": BASE_ID.fullmatch(old) and BASE_ID.fullmatch(new) and new != old,
                "retire": BASE_ID.fullmatch(old) and new == "-",
                "new": old == "-" and BASE_ID.fullmatch(new),
            }[disposition]
            if not fits:
                errors.append(f"{where}: old '{old}' and new '{new}' do not fit disposition {disposition}")
                continue
            if item not in ITEMS:
                errors.append(f"{where}: item must be one of S1 to S11, not '{item}'")
            if (disposition == "retire") != (name == "retired.tsv"):
                errors.append(f"{where}: retire rows belong in retired.tsv, and only they")
            rows.append((name, where, old, disposition, new))
    return rows, errors


def map_errors(rows, active):
    """The map against the active rules, and the reservation conditions."""
    errors = []
    olds = [old for _, _, old, _, _ in rows if old != "-"]
    for rule in sorted(active - set(olds)):
        errors.append(f"rule map: active rule {rule} is missing from the rule map")
    for rule in sorted({old for old in olds if olds.count(old) > 1}):
        errors.append(f"rule map: active rule {rule} appears {olds.count(rule)} times in the rule map")
    for rule in sorted(set(olds) - active):
        errors.append(f"rule map: {rule} is not a rule of the active specification")
    reserved = {}
    for name, where, old, disposition, new in rows:
        if disposition in RESERVING:
            reserved.setdefault(new, []).append((name, where))
            if new != old and new in olds:
                errors.append(f"{where}: reserves {new}, which is another row's old id")
    for rule, places in sorted(reserved.items()):
        if len(places) > 1:
            errors.append(f"rule map: {rule} is reserved by {len(places)} rows: "
                          + ", ".join(where for _, where in places))
    for name, where, old, disposition, new in rows:
        if disposition == "merge" and new not in reserved:
            errors.append(f"{where}: merge receiver {new} is reserved by no keep, renumber or new row")
    return {rule: places[0][0] for rule, places in reserved.items()}, errors


def mapped_rules(case_rules, dispositions):
    """A manifest case's rule ids in the redesigned language (README, ledger)."""
    result = []
    for rule in case_rules:
        disposition, new = dispositions.get(runner.base_rule(rule), ("keep", None))
        target = rule if disposition == "keep" else (None if disposition == "retire" else new)
        if target is not None and target not in result:
            result.append(target)
    return result


def ledger_errors(root, known, dispositions):
    """The ledger's form, and each entry's overlaid case through the runner."""
    errors = []
    cases, _ = load_manifest(root / MANIFEST)
    manifest = {case.get("id"): case for case in cases}
    next_cases = root / NEXT_CASES
    next_sources = runner.case_source_names(next_cases) if next_cases.is_dir() else set()
    manifest_sources = runner.case_source_names(root / CASES)
    entries, seen = {}, {}
    directory = root / LEDGER
    for path in sorted(directory.glob("*.jsonl")) if directory.is_dir() else []:
        for number, line in enumerate(path.read_text().splitlines(), 1):
            where = f"{LEDGER / path.name}:{number}"
            if not line.strip():
                continue
            try:
                entry = json.loads(line)
            except ValueError:
                entry = None
            if not isinstance(entry, dict):
                errors.append(f"{where}: is not a JSON object")
                continue
            if not LEDGER_FIELDS <= set(entry) or set(entry) - LEDGER_FIELDS - {"rules"}:
                errors.append(f"{where}: fields must be id, target, class, why and optional rules")
                continue
            case_id = entry["id"]
            if not isinstance(case_id, str) or not isinstance(entry["why"], str) or not entry["why"]:
                errors.append(f"{where}: id and why must be nonempty strings")
                continue
            if entry["class"] not in CLASSES:
                errors.append(f"{where}: unknown class {entry['class']!r}")
            if case_id in seen:
                errors.append(f"{where}: case {case_id} already has a ledger entry at {seen[case_id]}")
                continue
            seen[case_id] = where
            entries[case_id] = (where, entry)
    for case_id, (where, entry) in entries.items():
        in_manifest = case_id in manifest
        has_new_source = f"{case_id}.wf" in next_sources or f"{case_id}/" in next_sources
        if not in_manifest and not has_new_source:
            errors.append(f"{where}: case {case_id} names no manifest case and no case source in {NEXT_CASES}")
            continue
        if entry["class"] == "new-case" and in_manifest:
            errors.append(f"{where}: new-case entry {case_id} has a manifest case")
            continue
        if entry["class"] != "new-case" and not in_manifest:
            errors.append(f"{where}: case {case_id} has no manifest case and is not a new-case entry")
            continue
        rules = entry["rules"] if "rules" in entry else mapped_rules(
            manifest[case_id].get("rules") or [] if in_manifest else [], dispositions)
        sources, cases_dir = ((manifest_sources, root / CASES) if in_manifest
                              else (next_sources, next_cases))
        for error in runner.expectation_errors(case_id, entry["target"], rules, known,
                                               sources, cases_dir):
            errors.append(f"{where}: {error}")
    pending = 0
    for case_id, case in manifest.items():
        if case_id in entries:
            continue
        rules = mapped_rules(case.get("rules") or [], dispositions)
        if runner.expectation_errors(case_id, case.get("expect"), rules, known,
                                     manifest_sources, root / CASES):
            pending += 1
    return len(entries), pending, errors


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

    active, _ = runner.spec_rule_ids(root)
    rows, form = read_map(root)
    errors += form
    reserved, reservation = map_errors(rows, active)
    errors += reservation
    dispositions = {old: (disposition, new) for _, _, old, disposition, new in rows if old != "-"}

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

    for path in (CORE, APPENDIX):
        blocks, form = rule_blocks(str(path), texts[path])
        errors += form
        for rule, part in blocks:
            if rule not in reserved:
                errors.append(f"{path}: [{rule}] is defined but reserved by no map row")
            elif part is None or reserved[rule] != f"{part}.tsv":
                errors.append(f"{path}: [{rule}] is defined in part {part} but reserved in {RULES / reserved[rule]}")

    known = defined | set(reserved)
    entries, pending, ledger = ledger_errors(root, known, dispositions)
    errors += ledger
    summary = (f"spec-next: {len(rows)} map rows, {len(reserved)} reserved ids, "
               f"{len(defined)} rules written, {entries} ledger entries; "
               f"{pending} manifest cases still need a ledger entry")
    return errors, summary


# The self-test's repository: an active specification of six rules, a
# manifest of three cases, and a draft that maps every rule and writes one.
FIXTURE_ACTIVE = """# Kernel Specification

[OLD-1] Kept.
[OLD-2] Merged. See [OLD-1].
[OLD-3] Retired.
[OLD-4] Renumbered.
[OLD-5] Kept in the appendix.
[OLD-6] Kept.
"""
FIXTURE_CORE = "\n".join(
    [CORE_HEADINGS[0], ""]
    + [line for heading in CORE_HEADINGS[1:] for line in (heading, "", "Owns.", "")]
).replace(
    "## 2. Execution model\n\nOwns.\n",
    "## 2. Execution model\n\nOwns.\n\n"
    "[NEW-1] A new rule, citing [OLD-1] and [NEW-2].\nIts body.\n"
    "Rejection: [NEW-1] at the statement, payload the place.\n\n"
    "[OLD-1] A kept rule.\nRejection: none.\n",
)
FIXTURE_APPENDIX = "\n".join(
    [APPENDIX_HEADINGS[0], ""]
    + [line for heading in APPENDIX_HEADINGS[1:] for line in (heading, "", "Owns.", "")]
)
FIXTURE_MAPS = {
    "02.tsv": [("OLD-1", "keep", "OLD-1"), ("OLD-2", "merge", "NEW-1"),
               ("-", "new", "NEW-1"), ("OLD-4", "renumber", "NEW-2"),
               ("OLD-6", "keep", "OLD-6")],
    "B.tsv": [("OLD-5", "keep", "OLD-5")],
    "retired.tsv": [("OLD-3", "retire", "-")],
}
FIXTURE_MANIFEST = [
    {"id": "kept", "rules": ["OLD-1"], "expect": {"kind": "accept"}, "doc": "d"},
    {"id": "merged", "rules": ["OLD-2", "OLD-1"], "expect": {"kind": "reject", "rule": "OLD-2"}, "doc": "d"},
    {"id": "retired", "rules": ["OLD-3"], "expect": {"kind": "accept"}, "doc": "d"},
]
FIXTURE_LEDGER = {
    "t1.jsonl": [
        {"id": "merged", "target": {"kind": "reject", "rule": "NEW-1"}, "class": "rule-id-only", "why": "w"},
        {"id": "retired", "target": {"kind": "accept"}, "rules": ["NEW-2"], "class": "derivation-stronger", "why": "w"},
    ],
    "t2.jsonl": [
        {"id": "fresh", "target": {"kind": "accept"}, "rules": ["OLD-6"], "class": "new-case", "why": "w"},
    ],
}


def write_fixture(root, core=FIXTURE_CORE, appendix=FIXTURE_APPENDIX, maps=None, ledger=None,
                  active=FIXTURE_ACTIVE):
    (root / "spec/next/rules").mkdir(parents=True)
    (root / CASES).mkdir(parents=True)
    (root / NEXT_CASES).mkdir(parents=True)
    (root / LEDGER).mkdir(parents=True)
    (root / runner.ACTIVE_SPEC).write_text(active)
    (root / CORE).write_text(core)
    (root / APPENDIX).write_text(appendix)
    maps = FIXTURE_MAPS if maps is None else maps
    for name in MAP_FILES:
        rows = ["\t".join(MAP_HEADER)] + ["\t".join(row + ("S1", "")) if len(row) == 3 else "\t".join(row)
                                          for row in maps.get(name, [])]
        (root / RULES / name).write_text("\n".join(rows) + "\n")
    (root / MANIFEST).write_text("".join(json.dumps(case) + "\n" for case in FIXTURE_MANIFEST))
    for case in FIXTURE_MANIFEST:
        (root / CASES / f"{case['id']}.wf").write_text("fn main() {}\n")
    (root / NEXT_CASES / "fresh.wf").write_text("fn main() {}\n")
    ledger = FIXTURE_LEDGER if ledger is None else ledger
    for name, entries in ledger.items():
        (root / LEDGER / name).write_text(
            "".join(entry if isinstance(entry, str) else json.dumps(entry) + "\n" for entry in entries))


def with_map(name, rows):
    maps = dict(FIXTURE_MAPS)
    maps[name] = rows
    return maps


def with_ledger(name, entries):
    ledger = dict(FIXTURE_LEDGER)
    ledger[name] = entries
    return ledger


def core_with(old, new):
    assert old in FIXTURE_CORE, old
    return FIXTURE_CORE.replace(old, new, 1)


ENTRY = {"id": "kept", "target": {"kind": "accept"}, "class": "rule-id-only", "why": "w"}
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
    ("a Rejection line naming another rule", {"core": core_with("Rejection: [NEW-1] at", "Rejection: [OLD-1] at")},
     "its Rejection line names [OLD-1], not its own rule"),
    # (d) the map
    ("an active rule missing from the map", {"maps": with_map("02.tsv", FIXTURE_MAPS["02.tsv"][:-1])},
     "active rule OLD-6 is missing from the rule map"),
    ("an active rule repeated in the map", {"maps": with_map("05.tsv", [("OLD-6", "merge", "NEW-1")])},
     "active rule OLD-6 appears 2 times in the rule map"),
    ("an old id that is not active", {"maps": with_map("05.tsv", [("OLD-9", "merge", "NEW-1")])},
     "OLD-9 is not a rule of the active specification"),
    ("an invalid disposition", {"maps": with_map("B.tsv", [("OLD-5", "kept", "OLD-5")])},
     "invalid disposition 'kept'"),
    ("a new column that does not fit its disposition", {"maps": with_map("B.tsv", [("OLD-5", "keep", "NEW-5")])},
     "do not fit disposition keep"),
    ("an id reserved by two rows", {"maps": with_map("05.tsv", [("-", "new", "NEW-2")])},
     "NEW-2 is reserved by 2 rows"),
    ("a merge receiver no row reserves", {"maps": with_map("02.tsv", [("OLD-1", "keep", "OLD-1"), ("OLD-2", "merge", "NEW-7"),
                                                                       ("-", "new", "NEW-1"), ("OLD-4", "renumber", "NEW-2"),
                                                                       ("OLD-6", "keep", "OLD-6")])},
     "merge receiver NEW-7 is reserved by no keep, renumber or new row"),
    ("a reserved id that is another row's old id", {"maps": with_map("05.tsv", [("-", "new", "OLD-3")])},
     "reserves OLD-3, which is another row's old id"),
    ("a retire row outside retired.tsv", {"maps": with_map("retired.tsv", []) | {"05.tsv": [("OLD-3", "retire", "-")]}},
     "retire rows belong in retired.tsv"),
    # (e) rules defined against the map
    ("a defined rule no row reserves", {"core": core_with("[OLD-1] A kept rule.\nRejection: none.\n",
                                                          "[OLD-1] A kept rule.\nRejection: none.\n\n[EXTRA-1] Extra.\nRejection: none.\n")},
     "[EXTRA-1] is defined but reserved by no map row"),
    ("a rule defined in another chapter than its map file's", {"core": core_with("[OLD-1] A kept rule.\nRejection: none.\n", "").replace(
        "## 9. Functions, calls and effects\n\nOwns.\n", "## 9. Functions, calls and effects\n\nOwns.\n\n[OLD-1] A kept rule.\nRejection: none.\n")},
     "[OLD-1] is defined in part 09 but reserved in spec/next/rules/02.tsv"),
    # (f) the ledger
    ("a malformed ledger line", {"ledger": with_ledger("t3.jsonl", ["not json\n"])},
     "t3.jsonl:1: is not a JSON object"),
    ("a ledger line with a field too many", {"ledger": with_ledger("t3.jsonl", [ENTRY | {"old": {"kind": "accept"}}])},
     "fields must be id, target, class, why and optional rules"),
    ("a class outside the closed list", {"ledger": with_ledger("t3.jsonl", [ENTRY | {"class": "other"}])},
     "unknown class 'other'"),
    ("a case id in two ledger files", {"ledger": with_ledger("t3.jsonl", [FIXTURE_LEDGER["t1.jsonl"][0]])},
     "case merged already has a ledger entry"),
    ("a ledger id that names no case", {"ledger": with_ledger("t3.jsonl", [ENTRY | {"id": "nowhere"}])},
     "case nowhere names no manifest case and no case source"),
    ("a new-case entry with a manifest case", {"ledger": with_ledger("t3.jsonl", [ENTRY | {"class": "new-case"}])},
     "new-case entry kept has a manifest case"),
    ("an entry without a manifest case that is not new-case", {"ledger": with_ledger("t2.jsonl", [FIXTURE_LEDGER["t2.jsonl"][0] | {"class": "rule-id-only"}])},
     "case fresh has no manifest case and is not a new-case entry"),
    ("an overlaid case with no rules", {"ledger": with_ledger("t1.jsonl", [FIXTURE_LEDGER["t1.jsonl"][0],
                                                                           {k: v for k, v in FIXTURE_LEDGER["t1.jsonl"][1].items() if k != "rules"}])},
     "retired: rules must be a nonempty list"),
    ("an overlaid case citing an unreserved rule", {"ledger": with_ledger("t1.jsonl", [FIXTURE_LEDGER["t1.jsonl"][0] | {"rules": ["NEW-1", "OLD-3"]},
                                                                                       FIXTURE_LEDGER["t1.jsonl"][1]])},
     "merged: unknown rules: OLD-3"),
    ("a target reject rule missing from the overlaid rules", {"ledger": with_ledger("t1.jsonl", [FIXTURE_LEDGER["t1.jsonl"][0] | {"target": {"kind": "reject", "rule": "NEW-2"}},
                                                                                                 FIXTURE_LEDGER["t1.jsonl"][1]])},
     "merged: reject rule must appear in case rules"),
    ("a target diagnostic rule missing from the overlaid rules", {"ledger": with_ledger("t1.jsonl", [FIXTURE_LEDGER["t1.jsonl"][0] | {"target": {"kind": "reject", "diagnostics": [
        {"rule": "NEW-2", "source_ordinal": 0, "byte_start": 0, "byte_end": 1}]}}, FIXTURE_LEDGER["t1.jsonl"][1]])},
     "diagnostics[0]: reject rule must appear in case rules"),
]


def self_test():
    failures = []
    with tempfile.TemporaryDirectory() as scratch:
        root = Path(scratch) / "good"
        write_fixture(root)
        errors, summary = check(root)
        if errors:
            failures.append("the good fixture fails: " + "; ".join(errors))
        elif "3 ledger entries" not in summary or "0 manifest cases still" not in summary:
            failures.append(f"the good fixture's summary is wrong: {summary}")
        for number, (fault, arguments, message) in enumerate(FAULTS):
            root = Path(scratch) / f"fault-{number}"
            write_fixture(root, **arguments)
            errors, _ = check(root)
            if not any(message in error for error in errors):
                failures.append(f"{fault}: expected a failure naming '{message}', got {errors}")
        # Without the ledger, the merged and retired cases are still to be entered.
        root = Path(scratch) / "pending"
        write_fixture(root, ledger={"t2.jsonl": FIXTURE_LEDGER["t2.jsonl"]})
        errors, summary = check(root)
        if errors or "2 manifest cases still need a ledger entry" not in (summary or ""):
            failures.append(f"the pending count is wrong: {errors} {summary}")
        shutil.rmtree(scratch, ignore_errors=True)
    for failure in failures:
        print(f"spec-next self-test: {failure}", file=sys.stderr)
    if failures:
        raise SystemExit(1)
    print(f"spec-next self-test: the good fixture passes and {len(FAULTS)} faults fail as named")


def main():
    if sys.argv[1:] == ["--self-test"]:
        self_test()
        return
    if sys.argv[1:]:
        raise SystemExit("usage: check-spec-next.py [--self-test]")
    errors, summary = check(ROOT)
    for error in errors:
        print(f"spec-next: {error}", file=sys.stderr)
    if errors:
        raise SystemExit(1)
    print(summary)


if __name__ == "__main__":
    main()
