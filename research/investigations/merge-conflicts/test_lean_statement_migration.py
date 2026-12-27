#!/usr/bin/env python3
"""Replay #2057 with the original local work commits available in Git."""

import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile


BASE = "ffb1849141e616403e03c8930aba86007ba8927f"
LAYOUT_BASE = "b2bd93f292d07ee8e468433eef9772cf772a3750"
CALLS = "a320c424db68ccc153710aa908a4cb88333af7dd"
ENTRY = "48668984f8f3783cfb22566f1dc93f2228e6934c"
FORMS = "baafb3ca1e68bf3059a31a4dfb1279c778312d87"
COMPOSITION = "8c678f6f921273b3258417da9a1bd851f0b329ba"
TOOL = Path("proof/split-statements.py")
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
    notes = command(1, "migrate", ENTRY, target, scratch / "entry")
    assert "outside split conflict: research/investigations/spec-redesign/LEAN-L8.md" in notes
    assert not (scratch / "entry/apply/research").exists()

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


def test_state_assignments():
    historical = "019a76df5497fd4f5fccd5b374b2ecbae4d56956"
    left, right = f"{historical}^1", f"{historical}^2"
    base = git("merge-base", left, right).stdout.decode().strip()
    # Each original field comment named the two owners together.
    rows = []
    owners = []
    for rev in (left, base, right):
        source = blob(rev, f"{ROOT}/SafetyPremises.lean").decode()
        parts, moved = TOOL_FUNCTIONS["split"]("SafetyPremises", source, {})
        row = re.search(r"- `inOrder`:(.*?)- `overlapped`:", parts["States"], re.S)[1]
        rows.append(row)
        owners.append(re.search(r"(#\d+) and (#\d+)\n  about a call", moved).groups())
    assert rows[0] == rows[1] == rows[2]
    assert owners == [("#2180", "#2192"), ("#2180", "#1995"), ("#2187", "#1995")]
    assert "ExitSources" in rows[0] and "body return account" in rows[0]
    print("The historical WriteGives edits leave the same field comment and preserve both owner changes")


def test_declarations():
    from collections import Counter

    commands = r"(?:def|abbrev|theorem|structure|inductive|instance)"
    boundary = re.compile(r"(?m)^(?=" + commands + r" |/-|(?:namespace|end|section|variable|open|mutual)\b)")

    def declarations(source):
        return Counter(part.strip() for part in boundary.split(source)
                       if re.match(commands + r" ", part))

    counts = {}
    for module in ("DescribeStatements", "RowActsStatements", "SafetyPremises", "SafetyProof"):
        path = Path(ROOT) / module
        assert all(line.startswith("import ") for line in path.with_suffix(".lean").read_text().splitlines())
        before = declarations(blob(LAYOUT_BASE, f"{path}.lean").decode())
        after = sum((declarations(part.read_text()) for part in path.glob("*.lean")), Counter())
        assert before == after, module
        counts[module] = sum(before.values())
    print(f"Declaration source matches the original: {counts}")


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


def main():
    status = git("status", "--porcelain").stdout
    index = index_hash()
    with tempfile.TemporaryDirectory() as directory:
        scratch = Path(directory)
        test_replay(scratch, "HEAD")
        test_sources(scratch)
        test_state_assignments()
        test_declarations()
        test_attributed_insertion()
        test_open_scope()
        test_safety_scope_boundary(scratch)
        test_renamed_destination(scratch)
    assert git("status", "--porcelain").stdout == status
    assert index_hash() == index
    print("Original index and worktree status are preserved")


if __name__ == "__main__":
    main()
