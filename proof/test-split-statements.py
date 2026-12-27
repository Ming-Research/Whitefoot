#!/usr/bin/env python3
"""Replay #2057 with the original local work commits available in Git."""

import hashlib
import json
import os
from collections import Counter
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile
import unittest


BASE = "ffb1849141e616403e03c8930aba86007ba8927f"
LAYOUT_BASE = "b2bd93f292d07ee8e468433eef9772cf772a3750"
CALLS = "a320c424db68ccc153710aa908a4cb88333af7dd"
ENTRY = "48668984f8f3783cfb22566f1dc93f2228e6934c"
FORMS = "baafb3ca1e68bf3059a31a4dfb1279c778312d87"
COMPOSITION = "8c678f6f921273b3258417da9a1bd851f0b329ba"
TOOL = Path(os.environ.get("WF_2057_TEST_TOOL", "proof/split-statements.py"))
ROOT = "proof/Whitefoot"
DESCRIBE = f"{ROOT}/DescribeStatements"
FORMS_CUT = "/-- `FormsTake.arrives` alone:"
TOOL_FUNCTIONS = runpy.run_path(str(TOOL))
git = TOOL_FUNCTIONS["git"]
blob = TOOL_FUNCTIONS["blob"]
object_id = TOOL_FUNCTIONS["object_id"]
project = TOOL_FUNCTIONS["project"]
tree = TOOL_FUNCTIONS["tree"]


def command(status, *args):
    result = subprocess.run([sys.executable, str(TOOL), *map(str, args)],
                            capture_output=True, text=True)
    assert result.returncode == status, result
    verb = next(arg for arg in args if arg in ("generate", "migrate"))
    print(f"{verb}: exit {result.returncode}")
    print(result.stdout + result.stderr, end="")
    return result.stdout + result.stderr


def git_merge(base, work, main):
    result = git("merge-tree", "--write-tree", f"--merge-base={base}", "-z",
                 work, main, statuses=(0, 1))
    parts = result.stdout.split(b"\0")
    return result.returncode, parts[0].decode(), parts[1:]


def index_hash():
    index = Path(git("rev-parse", "--git-path", "index").stdout.decode().strip())
    return hashlib.sha256(index.read_bytes()).digest()


def test_replay(scratch, target):
    # The two works added different declarations at the same spot.
    ancestor = f"{BASE}^{{tree}}"
    status, _, before = git_merge(ancestor, f"{CALLS}^{{tree}}", f"{ENTRY}^{{tree}}")
    assert status == 1 and any(b"\t" + DESCRIBE.encode() + b".lean" in x for x in before)
    projected = [tree(rev, project(rev, {}, base=BASE if rev != BASE else None)[0], scratch)
                 for rev in (BASE, CALLS, ENTRY)]
    status, merged, after = git_merge(*projected)
    assert status == 1
    conflicts = {record.split(b"\t", 1)[1] for record in after if b"\t" in record}
    assert conflicts == {b"proof/Whitefoot/DescribeProof/Entries.lean"}, conflicts
    assert b"def EntriesRead " in blob(merged, f"{DESCRIBE}/Common.lean")
    premises = blob(merged, f"{DESCRIBE}/Premises.lean")
    for name in (b"CalleesNamed", b"ReferentProper", b"PassedProper",
                 b"ReadsKeptApart", b"EntryReadsApart", b"entryReads", b"entered"):
        assert name in premises, name
    for name in (b"Whitefoot.OwnProofs.WritesUnder", b"Whitefoot.EntryRegions"):
        assert name in blob(merged, f"{ROOT}.lean"), name
    print("Independent declarations merge, with only the Entries proof in conflict")

    command(0, "migrate", CALLS, target, scratch / "calls")
    entry = scratch / "entry"
    note_path = "research/investigations/spec-redesign/LEAN-L8.md"
    notes = command(1, "migrate", ENTRY, target, entry)
    assert f"outside split conflict: {note_path}" in notes.splitlines()
    applied = (entry / "apply.txt").read_text().splitlines()
    assert f"{DESCRIBE}/Common.lean" in applied
    assert note_path not in applied
    assert note_path not in (entry / "remove.txt").read_text().splitlines()
    assert not (entry / "apply" / note_path).exists()
    print("#2165: migrate exit 1, outside conflict reported and excluded from both apply lists")

    assert "ambiguous insertion" in command(2, "migrate", FORMS, target, scratch / "ambiguous")
    assert not (scratch / "ambiguous").exists()
    adjustments = {"work": {"RowActsStatements": {FORMS_CUT: FORMS_CUT}}}
    boundary = scratch / "boundaries.json"
    boundary.write_text(json.dumps(adjustments))
    result = scratch / "forms"
    notes = command(1, "--boundaries", boundary, "migrate", FORMS, target, result)
    assert "review moved comments" in notes
    assert {line for line in notes.splitlines() if " conflict:" in line} == {
        "outside split conflict: proof/Whitefoot/ConcurrencyProof/CopiesUnnamed.lean",
        "outside split conflict: proof/Whitefoot/SourceCopies.lean",
    }
    assert b"def Reader.EdgeTakenBy " in (result / f"apply/{ROOT}/RowActsStatements/Forms.lean").read_bytes()
    assert b"theorem StartTyped.callerPlain" not in (result / f"apply/{ROOT}/SafetyProof/Start.lean").read_bytes()
    start_typed = f"{ROOT}/StartTyped.lean"
    ancestor = git("merge-base", FORMS, target).stdout.decode().strip()
    projected = [tree(rev, project(rev, overrides)[0], scratch)
                 for rev, overrides in ((ancestor, {}), (FORMS, adjustments["work"]))]
    status, merged, _ = git_merge(*projected, target)
    assert status == 1 and b"theorem StartTyped.callerPlain" in blob(merged, start_typed)
    assert not (result / f"apply/{start_typed}").exists()

    base = git("merge-base", FORMS, COMPOSITION).stdout.decode().strip()
    status, _, records = git_merge(f"{base}^{{tree}}", f"{FORMS}^{{tree}}", f"{COMPOSITION}^{{tree}}")
    assert status == 1 and any(b"\tproof/Whitefoot/DescribeProof/Compose.lean" in r for r in records)


def test_sources(scratch):
    first, second, updated = [scratch / name for name in ("first", "second", "updated")]
    command(0, "generate", LAYOUT_BASE, first)
    command(0, "generate", LAYOUT_BASE, second)
    command(0, "generate", FORMS, updated)
    expected = sorted(p.relative_to(first) for p in first.rglob("*") if p.is_file())
    assert expected == sorted(p.relative_to(second) for p in second.rglob("*") if p.is_file())
    for path in expected:
        assert (first / path).read_bytes() == (second / path).read_bytes()
        if path.suffix == ".lean":
            assert (first / path).read_bytes() == path.read_bytes(), path
    assert b"def Reader.EdgeTakenBy " in (updated / f"{ROOT}/RowActsStatements/Forms.lean").read_bytes()
    assert b"theorem StartTyped.callerPlain" not in (updated / f"{ROOT}/SafetyProof/Start.lean").read_bytes()
    assert "rev-parse" in command(2, "migrate", "missing-work-2057", "HEAD", scratch / "missing")
    assert not (scratch / "missing").exists()

    split = TOOL_FUNCTIONS["split"]
    path = f"{DESCRIBE}.lean"
    original = blob(BASE, path).decode()
    heading = "/-! ## Piece 4:"
    line = next(line for line in original.splitlines(keepends=True) if line.startswith(heading))
    for wrong, count in (("", 0), (line * 2, 2)):
        try:
            split("DescribeStatements", original.replace(line, wrong), {})
        except ValueError as error:
            assert f"found {count}" in str(error), error
        else:
            raise AssertionError(f"expected an error for {count} boundary matches")


def without_comments(source):
    """Mask Lean comments while leaving strings and line boundaries intact."""
    tokens = re.compile(r'/-|-/|--[^\n]*|"(?:[^"\\]|\\.)*"')
    bounds = re.compile(r"/-|-/" )
    depth = 0
    offset = 0
    pieces = []
    while match := (bounds if depth else tokens).search(source, offset):
        pieces.append(re.sub(r"[^\n]", " ", source[offset:match.start()])
                      if depth else source[offset:match.start()])
        token = match[0]
        if token == "/-":
            depth += 1
        if token == "-/":
            depth -= 1
        pieces.append(" " * len(token) if depth or token.startswith(("--", "-/")) else token)
        offset = match.end()
    assert depth == 0
    pieces.append(source[offset:])
    return "".join(pieces)


def declarations(source):
    """Read only the top-level forms that occur in the four original modules."""
    commands = r"(def|abbrev|theorem|structure|inductive|instance|namespace|end|section|variable|open|mutual)"
    boundary = re.compile(r"(?m)^" + commands + r"(?=[ \n])")
    source = without_comments(source)
    starts = list(boundary.finditer(source))
    scopes = []
    inventory = Counter()
    for i, match in enumerate(starts):
        stop = starts[i + 1].start() if i + 1 < len(starts) else len(source)
        text = "\n".join(line.rstrip() for line in source[match.start():stop].splitlines()).rstrip()
        command = match[1]
        if command in ("namespace", "section", "mutual"):
            scopes.append((text, []))
        elif command == "end":
            scope, members = scopes.pop()
            assert text.removeprefix("end").strip() == scope.partition(" ")[2], (text, scope)
            if scope == "mutual":
                inventory[tuple(members)] += 1
        elif command in ("open", "variable"):
            scopes[-1][1].append(text)
        else:
            context = tuple((name, tuple(values)) for name, values in scopes if name != "mutual")
            declaration = (context, text)
            if scopes[-1][0] == "mutual":
                scopes[-1][1].append(declaration)
            else:
                inventory[(declaration,)] += 1
    assert not scopes, scopes
    return inventory


def test_declarations():

    counts = {}
    for module in ("DescribeStatements", "RowActsStatements", "SafetyPremises", "SafetyProof"):
        path = Path(ROOT) / module
        assert all(line.startswith("import ") for line in path.with_suffix(".lean").read_text().splitlines())
        before = declarations(blob(LAYOUT_BASE, f"{path}.lean").decode())
        after = sum((declarations(part.read_text()) for part in path.glob("*.lean")), Counter())
        assert before == after, module
        counts[module] = sum(len(group) * count for group, count in before.items())
    assert counts == {"DescribeStatements": 136, "RowActsStatements": 52,
                      "SafetyPremises": 15, "SafetyProof": 17}, counts
    print(f"Declaration source, namespaces, parameters and mutual groups match: {counts}")
    actual = "namespace Kernel\nvariable (α : Type)\nmutual\ndef a := α\ndef b := α\nend\nend Kernel\n"
    separate = actual.replace("mutual\n", "").replace("\nend\n", "\n")
    for wrong in (actual.replace("Kernel", "Other"), actual.replace("α : Type", "α : Prop"), separate):
        assert declarations(actual) != declarations(wrong)


def test_attributed_insertion():
    source = blob(BASE, f"{DESCRIBE}.lean").decode()
    anchor = "/-- What each piece takes of a program"
    changed = source.replace(anchor, "@[simp] def migrationProbe : Nat := 0\n\n" + anchor)
    split = TOOL_FUNCTIONS["split"]
    try:
        split("DescribeStatements", changed, {}, source)
    except ValueError as error:
        assert "ambiguous insertion" in str(error), error
    else:
        raise AssertionError("accepted an ambiguous attributed declaration")
    parts, _ = split("DescribeStatements", changed, {anchor: anchor}, source)
    assert "@[simp] def migrationProbe" in parts["Common"]


def test_open_scope():
    source = blob(BASE, f"{ROOT}/SafetyProof.lean").decode()
    changed = source.replace("open ReadyArrivalsProof", "open ReadyArrivalsProof Kernel")
    parts, _ = TOOL_FUNCTIONS["split"]("SafetyProof", changed, {})
    for part in parts.values():
        assert part.splitlines().count("open ReadyArrivalsProof Kernel") == 1
        assert "Kernel" not in part.splitlines()


def test_safety_scope_boundary(scratch):
    path = f"{ROOT}/SafetyProof.lean"
    composition = f"{ROOT}/SafetyProof/Composition.lean"
    anchor = "/-- The composition, for every start of the entry"
    replacement = anchor.replace("every", "each")
    source = blob(LAYOUT_BASE, path)
    edited = source.replace(anchor.encode(), replacement.encode())
    assert source != edited
    work_tree = tree(LAYOUT_BASE, {path: edited}, scratch)
    work = object_id("commit-tree", work_tree, "-p", LAYOUT_BASE, "-m", "Edit the composition doc comment")
    boundary = scratch / "safety-boundary.json"
    mapping = {"SafetyProof": {anchor: replacement}}
    boundary.write_text(json.dumps({"source": mapping, "work": mapping}))

    generated = scratch / "safety-generated"
    migrated = scratch / "safety-migrated"
    assert anchor in command(2, "generate", work, generated)
    assert anchor in command(2, "migrate", work, "HEAD", migrated)
    command(0, "--boundaries", boundary, "generate", work, generated)
    command(0, "--boundaries", boundary, "migrate", work, "HEAD", migrated)
    expected = blob("HEAD", composition).replace(anchor.encode(), replacement.encode())
    assert (generated / composition).read_bytes() == expected
    assert (migrated / "apply" / composition).read_bytes() == expected
    assert (migrated / "apply.txt").read_text().splitlines() == [composition]


def test_renamed_destination(scratch):
    # Make two test commits without moving refs or changing the checkout.
    row = f"{ROOT}/RowActsStatements"
    old, new = f"{row}/Forms.lean", f"{row}/EdgeForms.lean"
    source = blob(BASE, row + ".lean")
    edited = source.replace(b"def FormsReachEdges : Prop :=", "def FormsReachEdges : Prop :=\n  True →".encode())
    work_tree = tree(BASE, {row + ".lean": edited}, scratch)
    work = object_id("commit-tree", work_tree, "-p", BASE, "-m", "Edit the old form statement")
    target_tree = tree("HEAD", {new: blob("HEAD", old)}, scratch)
    env = dict(os.environ, GIT_INDEX_FILE=str(scratch / "index"))
    git("read-tree", target_tree, env=env)
    git("update-index", "--force-remove", "--", old, env=env)
    target = object_id("commit-tree", object_id("write-tree", env=env),
                       "-p", "HEAD", "-m", "Rename the split form statement")
    result = scratch / "renamed"
    command(0, "migrate", work, target, result)
    assert new in (result / "apply.txt").read_text().splitlines()
    assert "def FormsReachEdges : Prop :=\n  True →" in (result / "apply" / new).read_text()
    assert not (result / "apply" / old).exists()


def test_split_conflicts(scratch):
    original = f"{ROOT}/RowActsStatements.lean"
    forms = f"{ROOT}/RowActsStatements/Forms.lean"
    unsplit = blob(LAYOUT_BASE, original)
    split = blob("HEAD", forms)
    signature = b"def FormsReachEdges : Prop :=\n  StepStaysCovered"
    left = signature.replace(b"StepStaysCovered", "True → StepStaysCovered".encode())
    right = signature.replace(b"StepStaysCovered", "False → StepStaysCovered".encode())
    assert signature in unsplit and signature in split
    target_forms = split.replace(signature, right)
    target = object_id("commit-tree", tree("HEAD", {forms: target_forms}, scratch),
                       "-p", "HEAD", "-m", "Edit FormsReachEdges in the split block")
    lo = unsplit.index(b"/-- Each form of a statement's row is its walks")
    hi = unsplit.index(b"/-- From the step that executed a row", lo)
    overrides = {"RowActsStatements": {
        "/-- Each form of a statement's row is its walks": "/-- From the step that executed a row",
    }}
    boundary = scratch / "removed-form-boundary.json"
    boundary.write_text(json.dumps({"work": overrides}))
    for name, edit in (("overlap", unsplit.replace(signature, left)),
                       ("delete-modify", unsplit[:lo] + unsplit[hi:])):
        work = object_id("commit-tree", tree(LAYOUT_BASE, {original: edit}, scratch),
                         "-p", LAYOUT_BASE, "-m", name)
        output = scratch / name
        extra = () if name == "overlap" else ("--boundaries", boundary)
        notes = command(1, *extra, "migrate", work, target, output)
        assert f"split path conflict: {forms}" in notes
        for listing in ("apply.txt", "remove.txt"):
            assert forms not in (output / listing).read_text().splitlines()
        assert (output / "conflicts/1" / forms).read_bytes() == split
        projected = project(work, overrides if extra else {}, base=LAYOUT_BASE)[0][forms]
        assert (output / "conflicts/2" / forms).read_bytes() == projected
        assert (output / "conflicts/3" / forms).read_bytes() == target_forms
        assert (b"def FormsReachEdges" in projected) == (name == "overlap")
        result = (output / "conflicts/result" / forms).read_bytes()
        assert b"<<<<<<<" in result and right.splitlines()[-1] in result
        if name == "overlap":
            assert left.splitlines()[-1] in result
        print(f"{name}: migrate exit 1, three stages and conflicted result retained")


class OldLayoutPreservation(unittest.TestCase):
    def test_existing_split_destination(self):
        # A tracked work-side file is Git input even when its path coincides
        # with a path the projection needs to create.
        path = f"{ROOT}/RowActsStatements/Forms.lean"
        content = b"namespace Kernel\ndef migrationPathProbe : Nat := 1\nend Kernel\n"
        git("cat-file", "-e", f"{LAYOUT_BASE}:{path}", statuses=(128,))
        with tempfile.TemporaryDirectory() as directory:
            scratch = Path(directory)
            work = object_id("commit-tree", tree(LAYOUT_BASE, {path: content}, scratch),
                             "-p", LAYOUT_BASE, "-m", "Add a file at a future split path")
            self.assertEqual(blob(work, path), content)
            for verb, revisions in (("generate", (work,)), ("migrate", (work, "HEAD"))):
                with self.subTest(verb=verb):
                    output = scratch / verb
                    result = subprocess.run([sys.executable, str(TOOL), verb, *revisions, str(output)],
                                            capture_output=True, text=True)
                    if result.returncode == 2:
                        self.assertIn(path, result.stderr)
                        self.assertFalse(output.exists())
                    elif verb == "migrate" and result.returncode == 1:
                        self.assertIn(f"split path conflict: {path}", result.stdout)
                        self.assertEqual((output / "conflicts/2" / path).read_bytes(), content)
                        for listing in ("apply.txt", "remove.txt"):
                            self.assertNotIn(path, (output / listing).read_text().splitlines())
                    else:
                        self.fail(f"{verb} exited {result.returncode} without reporting the tracked "
                                  f"file at {path}: {result.stdout}{result.stderr}")

    def test_open_scope_across_blocks(self):
        # Lean's plain open applies through the enclosing namespace in the
        # source file. Importing that file does not reopen the namespace.
        module = f"{ROOT}/RowActsStatements"
        path = module + ".lean"
        source = blob(LAYOUT_BASE, path)
        heading = next(line for line in source.splitlines(keepends=True)
                       if line.startswith(b"/-! ## The forms of a statement"))
        declaration = b"def migrationScopeProbe : Nat := succ 0"
        edit = source.replace(b"namespace Kernel\n", b"namespace Kernel\n\nopen Nat\n", 1)
        edit = edit.replace(heading, heading + b"\n" + declaration + b"\n", 1)
        with tempfile.TemporaryDirectory() as directory:
            scratch = Path(directory)
            work = object_id("commit-tree", tree(LAYOUT_BASE, {path: edit}, scratch),
                             "-p", LAYOUT_BASE, "-m", "Open Nat for a later row declaration")
            for verb, revisions, prefix in (("generate", (work,), ""),
                                            ("migrate", (work, "HEAD"), "apply")):
                with self.subTest(verb=verb):
                    output = scratch / verb
                    result = subprocess.run([sys.executable, str(TOOL), verb, *revisions, str(output)],
                                            capture_output=True, text=True)
                    if result.returncode == 2:
                        self.assertIn(path, result.stderr)
                        self.assertIn("open Nat", result.stderr)
                        self.assertFalse(output.exists())
                        continue
                    self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                    forms = (output / prefix / module / "Forms.lean").read_bytes()
                    before, found, _ = forms.partition(declaration)
                    self.assertTrue(found, "missing declaration from the old branch")
                    self.assertIn(b"open Nat", before.splitlines(),
                                  f"{verb} moved the declaration out of its Lean open scope")


def main():
    status = git("status", "--porcelain").stdout
    index = index_hash()
    with tempfile.TemporaryDirectory() as directory:
        scratch = Path(directory)
        test_replay(scratch, "HEAD")
        test_sources(scratch)
        test_declarations()
        test_attributed_insertion()
        test_open_scope()
        test_safety_scope_boundary(scratch)
        test_renamed_destination(scratch)
        test_split_conflicts(scratch)
    assert git("status", "--porcelain").stdout == status
    assert index_hash() == index
    print("Original index and worktree status are preserved")
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(OldLayoutPreservation)
    if not unittest.TextTestRunner(verbosity=2).run(suite).wasSuccessful():
        raise SystemExit(1)


if __name__ == "__main__":
    main()
