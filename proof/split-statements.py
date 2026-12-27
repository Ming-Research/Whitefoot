#!/usr/bin/env python3
"""Project pre-#2057 Lean sources into blocks and preview a three-way merge."""

import argparse
import difflib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


ROOT = "proof/Whitefoot"
D = "DescribeStatements"
R = "RowActsStatements"
P = "SafetyPremises"
S = "SafetyProof"
MODULES = (D, R, P, S)

# Each boundary starts at a section or at a complete declaration's doc comment.
# Repeated destinations join non-adjacent ranges in their original order.
BOUNDARIES = {
    D: [
        ("Common", "namespace Kernel"),
        ("Premises", "/-- What each piece takes of a program"),
        ("Formed", "/-! ## Piece 1:"),
        ("Others", "/-! ## Piece 5:"),
        ("Rows", "/-! ## Piece 2:"),
        ("References", "section Live"),
        ("Objects", "/-- The states of the objects no strand holds"),
        ("Operations", "/-- Acceptance excludes every site that is undefined"),
        ("ClauseReads", "/-- At an activation's entry what the clauses"),
        ("Entries", "/-! ## Piece 3:"),
        ("Headers", "/-! ## Piece 4:"),
        ("Entries", "/-! ## What piece 3 gives"),
        ("Sites", "/-! ## Piece 6:"),
        ("StartedCalls", "/-! ## Calls started before a loop"),
        ("Composition", "/-! ## The composition"),
    ],
    R: [
        ("Common", "namespace Kernel"),
        ("Evaluation", "/-! ## Evaluation"),
        ("Writes", "/-! ## Writes"),
        ("Storage", "/-! ## What the ownership views say"),
        ("WriteComposition", "def WritesTakeActs "),
        ("Evaluation", "/-- An expression that moves a binding"),
        ("Forms", "/-! ## The forms of a statement"),
        ("Arrivals", "/-- `FormsTake.arrives` alone:"),
        ("Forms", "/-- Each form of a statement's row is its walks"),
        ("Arrivals", "/-- From the step that executed a row"),
        ("Composition", "/-- Each form of a statement's row takes"),
    ],
    P: [
        ("Common", "namespace Kernel"),
        ("Ownership", "/-! ## Chapter 7"),
        ("Calls", "/-! ## Chapter 9"),
        ("States", "/-! ## Chapters 8, 10 and 11"),
        ("Contexts", "/-! ## Chapter 12"),
        ("Rows", "/-! ## The other reasons"),
        ("Composition", "/-- What each chapter's statements take"),
    ],
    S: [
        ("Composition", "namespace Kernel"),
        ("Start", "variable {R : Reader}"),
        ("Contexts", "/-- A choice permitted at each launch"),
        ("States", "/-- In an execution that overlaps no members"),
        ("Calls", "/-- The trusted base's condition on the supplied"),
        ("Ownership", "/-- The code realizes chapter 7"),
        ("Contexts", "/-- No member's next step waits"),
        ("Rows", "/-- Each read of the code gives"),
        ("Composition", "/-- No strand is stuck: each reason"),
    ],
}
DEPENDENCIES = {
    D: {
        "Premises": "Common", "Formed": "Premises", "Others": "Formed",
        "Rows": "Others", "References": "Rows", "Objects": "Rows",
        "Operations": "Formed", "ClauseReads": "References",
        "Headers": "Rows", "Entries": "ClauseReads Headers", "Sites": "Headers",
        "StartedCalls": "Formed", "Composition": "Entries Objects Operations Sites StartedCalls",
    },
    R: {
        "Writes": "Common", "Storage": "Writes", "WriteComposition": "Storage",
        "Evaluation": "Writes", "Forms": "Evaluation",
        "Arrivals": "Forms", "Composition": "Arrivals WriteComposition",
    },
    P: {
        "Ownership": "Common", "Calls": "Common", "States": "Common",
        "Contexts": "Common", "Rows": "Common",
        "Composition": "Ownership Calls States Contexts Rows",
    },
    S: {
        "Ownership": "Start", "Calls": "Start", "States": "Start",
        "Contexts": "Ownership", "Rows": "Ownership", "Composition": "Calls States Contexts Rows",
    },
}
DOCS = {
    (D, "Common"): """# The shared readings of symbolic execution (part L8)

A way of one machine step passes symbolic points where no machine stands.
`SymChain` gives the way, `Settles` relates its last arrival to the machine,
and `Moment` gives the trace and store it reads. Each piece speaks of the
way that begins at the last pass of its point (`Begins`, `StartsFrom`).
`DescribeProof/Compose.lean` composes the pieces by induction over machines.""",
    (D, "Rows"): "See `research/investigations/spec-redesign/LEAN-L8/RowEvaluation.md` for the division of the row proofs.",
    (D, "Entries"): "See `research/investigations/spec-redesign/LEAN-L8/Entry.md`, `BodyReturn.md` and `InPlaceCall.md` for the division of the call proofs.",
    (R, "Common"): """# The walks and writes of a row (part L8)

The row and its symbolic edge each walk expressions, places and guards and
make writes. `LEAN-L8/1881.md` compares their orders. The parts distinguish
what a walk or write does from the order in which a statement's form uses it.
A walk reads the expressions and places at the positions where they are typed
(`typedExprs`, `Walked`); `PlaceAt.InUse` identifies a place still in use.""",
    (R, "Evaluation"): "See `research/investigations/spec-redesign/LEAN-L8/RowEvaluation.md` for evaluation assignments.",
    (R, "Forms"): "See `research/investigations/spec-redesign/LEAN-L8/RowForms.md` for the division at the step that takes an edge.",
    (P, "Common"): """# The safety proof's readings (part L14)

The safety statements in `Safety.lean` quantify over a reader. A `Witness`
holds the maps and valuations that the proof chooses for that reader.
The premises below are conditions of the proof. Each chapter states what
it needs of the code and views, and `S5-PREMISES.md` records their sources.""",
    (S, "Composition"): """# The chapters give the safety statement (part L14)

`ChaptersGiveSafety` combines the chapters for an accepted program under
the trusted base. `Safety.lean` states the guarantees at the reader.
`firstCase_realizes` gives realization for one program. The remaining
constructs are tracked at the premises and in `StopOwner.unmodeled`.""",
}
CALL_PREMISES = "/-- Chapter 7's callees are the functions the symbolic code names."
ENTRY_READS = "/-- What an activation that a row entered finds at its first arrival"
START_SCOPE = "open ReadyArrivalsProof"
STATE_ASSIGNMENTS = re.compile(
    r"  value `?\(`WriteGives`, .*? about a call\); and that each value whose measure a relation of the state reads has",
    re.DOTALL,
)
STATE_ACCOUNT = """  value (`WriteGives`), as the accounts of row evaluation, body returns and
  in-place calls in `research/investigations/spec-redesign/LEAN-L8/` explain;
  and that each value whose measure a relation of the state reads has"""


def git(*args, data=None, env=None, statuses=(0,)):
    result = subprocess.run(["git", *args], input=data, capture_output=True, env=env)
    if result.returncode not in statuses:
        detail = (result.stderr or result.stdout).decode(errors="replace").strip()
        raise ValueError(f"git {args[0]} exited {result.returncode}: {detail}")
    return result


def object_id(*args, **kwargs):
    return git(*args, **kwargs).stdout.decode().strip()


def blob(revision, path):
    return git("show", f"{revision}:{path}").stdout


def find(lines, anchor):
    matches = [i for i, line in enumerate(lines) if line.startswith(anchor)]
    if len(matches) != 1:
        raise ValueError(f"expected one boundary {anchor!r}, found {len(matches)}")
    return matches[0]


def imports(names):
    return "".join(f"import {name}\n" for name in names)


def split(module, source, adjustments):
    lines = source.splitlines(keepends=True)
    start = find(lines, "namespace Kernel")
    end = find(lines, "end Kernel")
    if start >= end or any(line.strip() for line in lines[end + 1:]):
        raise ValueError("expected a complete namespace Kernel at the end")
    header_start = find(lines[:start], "/-!")
    external_imports = "".join(lines[:header_start]).strip()
    if any(line.strip() and not line.startswith("import ") for line in lines[:header_start]):
        raise ValueError("unexpected command before the module header")
    header = "".join(lines[header_start:start])
    if not header.strip().endswith("-/"):
        raise ValueError("expected a complete module header")

    cuts = BOUNDARIES[module].copy()
    if module == D and any(line.startswith(CALL_PREMISES) for line in lines):
        ordinary_cut = find(lines, cuts[1][1])
        call_cut = find(lines, CALL_PREMISES)
        if any(line.startswith(ENTRY_READS) for line in lines[call_cut:ordinary_cut]):
            raise ValueError("entry readings and call premises share a boundary; provide a placement")
        cuts[1] = ("Premises", CALL_PREMISES)
    cuts = [(part, adjustments.pop(anchor, anchor)) for part, anchor in cuts]
    if adjustments:
        raise ValueError(f"unknown boundaries: {', '.join(adjustments)}")

    offsets = [find(lines, anchor) for _, anchor in cuts] + [end]
    if offsets != sorted(set(offsets)) or offsets[0] != start:
        raise ValueError("boundaries must be ordered and cover the whole namespace")

    scope = ""
    if module == D:
        scope = lines[find(lines, "variable {R : Reader}")].strip()
    if module == P:
        at = find(lines, "variable {R : Reader}")
        scope = "".join(lines[at:at + 2]).strip()
    if module == S:
        scope = lines[find(lines, "variable {R : Reader}")].strip()

    parts = {}
    for (part, _), lo, hi in zip(cuts, offsets, offsets[1:]):
        section = "".join(lines[max(lo, start + 1):hi]).strip()
        if module == S:
            section = section.removeprefix(START_SCOPE).lstrip()
        if section.startswith(scope) and scope:
            section = section[len(scope):].lstrip()
        parts.setdefault(part, []).append(section)
    for part, sections in parts.items():
        use_scope = (module in (D, P) and part != "Common") or module == S
        intro = f"{external_imports}\n" if part == ("Start" if module == S else "Common") else ""
        intro += imports(f"Whitefoot.{module}.{p}" for p in DEPENDENCIES[module].get(part, "").split())
        doc = DOCS.get((module, part))
        content = [intro.rstrip(), f"/-!\n{doc}\n-/" if doc else "", "namespace Kernel"]
        if module == S:
            content.append(START_SCOPE)
        if use_scope:
            content.append(scope)
        content.extend(sections)
        content.append("end Kernel")
        text = "\n\n".join(filter(None, content)) + "\n"
        if module == P and part == "States":
            assignment = STATE_ASSIGNMENTS.search(text)
            if assignment:
                header += "\nStatePremises.inOrder\n" + assignment[0] + "\n"
                text = STATE_ASSIGNMENTS.sub(lambda _: STATE_ACCOUNT, text, count=1)
        parts[part] = text
    return parts, header


def project(revision, overrides):
    files, headers = {}, {}
    root = blob(revision, f"{ROOT}.lean")
    for module in MODULES:
        path = f"{ROOT}/{module}.lean"
        try:
            parts, headers[path] = split(module, blob(revision, path).decode(), overrides.pop(module, {}))
        except ValueError as error:
            raise ValueError(f"{revision}:{path}: {error}") from error
        names = [f"Whitefoot.{module}.{part}" for part in parts]
        files[path] = imports(names).encode()
        for part, text in parts.items():
            files[f"{ROOT}/{module}/{part}.lean"] = text.encode()
        old_import = f"import Whitefoot.{module}\n".encode()
        if root.count(old_import) != 1:
            raise ValueError(f"expected one root import of Whitefoot.{module}")
        root = root.replace(old_import, old_import + imports(names).encode())
    if any(overrides.values()):
        raise ValueError("unknown module in boundary overrides")
    files[f"{ROOT}.lean"] = root
    return files, headers


def tree(revision, files, scratch):
    env = dict(os.environ, GIT_INDEX_FILE=str(scratch / "index"))
    git("read-tree", revision, env=env)
    entries = []
    for path, content in files.items():
        oid = object_id("hash-object", "-w", "--stdin", data=content)
        entries.append(f"100644 {oid}\t{path}\0".encode())
    git("update-index", "-z", "--index-info", data=b"".join(entries), env=env)
    return object_id("write-tree", env=env)


def write(output, path, data):
    dest = output / path
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_bytes(data)


def migrate(branch, main, output, adjustments):
    base = git("merge-base", "--all", branch, main).stdout.decode().splitlines()
    if len(base) != 1:
        raise ValueError("migration requires a single common ancestor")
    base_files, base_headers = project(base[0], adjustments.get("base", {}))
    work_files, work_headers = project(branch, adjustments.get("work", {}))
    for module in MODULES:
        entry = blob(main, f"{ROOT}/{module}.lean")
        if not entry or any(not line.startswith(b"import ") for line in entry.splitlines()):
            raise ValueError(f"target must already contain the split {module}")
    with tempfile.TemporaryDirectory() as directory:
        scratch = Path(directory)
        base_tree = tree(base[0], base_files, scratch)
        work_tree = tree(branch, work_files, scratch)
    result = git("merge-tree", "--write-tree", f"--merge-base={base_tree}", "-z",
                 work_tree, main, statuses=(0, 1))
    records = iter(result.stdout.split(b"\0"))
    merged = next(records).decode()
    conflicts = {}
    if result.returncode == 1:
        for record in records:
            if not record:
                break
            metadata, path = record.split(b"\t", 1)
            _, oid, stage = metadata.decode().split()
            conflicts.setdefault(os.fsdecode(path), {})[stage] = oid
    paths = sorted(set(work_files) | set(base_files))
    added_or_modified = []
    removed = []
    changed = git("diff", "--no-renames", "--name-status", "-z", main, merged, "--", *paths).stdout
    changes = iter(changed.rstrip(b"\0").split(b"\0")) if changed else iter(())
    output.mkdir()
    for status, name in zip(changes, changes):
        path = os.fsdecode(name)
        if path in conflicts:
            if status != b"D":
                write(output, f"conflicts/result/{path}", blob(merged, path))
        elif status == b"D":
            removed.append(path)
        else:
            write(output, f"apply/{path}", blob(merged, path))
            added_or_modified.append(path)
    for path, stages in sorted(conflicts.items()):
        print(f"{'split path' if path in paths else 'outside split'} conflict: {path}")
        for stage, oid in stages.items():
            write(output, f"conflicts/{stage}/{path}", git("cat-file", "blob", oid).stdout)
    messages = []
    for count in records:
        if not count:
            break
        names = [os.fsdecode(next(records)) for _ in range(int(count))]
        kind, message = next(records).decode(), next(records).decode()
        messages.append({"paths": names, "kind": kind, "message": message})
    write(output, "merge-messages.json", (json.dumps(messages, indent=2) + "\n").encode())
    for name, values in (("apply.txt", added_or_modified), ("remove.txt", removed)):
        write(output, name, "".join(f"{path}\n" for path in values).encode())
    for path in sorted(work_headers):
        diff = "".join(difflib.unified_diff(base_headers[path].splitlines(keepends=True),
                                            work_headers[path].splitlines(keepends=True), path, path))
        if diff:
            print(f"review moved header: {path}")
            write(output, f"headers/{path}.diff", diff.encode())
    return result.returncode


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--boundaries", type=Path, help="JSON role/module/anchor overrides")
    commands = parser.add_subparsers(dest="command", required=True)
    generate = commands.add_parser("generate", help="write the split sources from an unsplit commit")
    generate.add_argument("revision")
    generate.add_argument("output", type=Path)
    migration = commands.add_parser("migrate", help="preview a pre-split branch against split main")
    migration.add_argument("branch")
    migration.add_argument("main")
    migration.add_argument("output", type=Path)
    args = parser.parse_args()
    try:
        adjustments = json.loads(args.boundaries.read_text()) if args.boundaries else {}
        if args.command == "migrate":
            branch = object_id("rev-parse", "--verify", f"{args.branch}^{{commit}}")
            target = object_id("rev-parse", "--verify", f"{args.main}^{{commit}}")
            return migrate(branch, target, args.output, adjustments)
        files, _ = project(args.revision, adjustments.get("source", {}))
        args.output.mkdir()
        for path, content in files.items():
            write(args.output, path, content)
    except (OSError, ValueError) as error:
        parser.exit(2, f"{error}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
