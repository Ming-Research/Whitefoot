#!/usr/bin/env python3
"""Replay ownership edits after distributing them across the complete block notes."""

from pathlib import Path
import re
import runpy
import subprocess
import tempfile


NOTES = Path("research/investigations/spec-redesign/LEAN-L8")
TOOL = runpy.run_path("proof/split-statements.py")
blob = TOOL["blob"]
git = TOOL["git"]


def merge(left, base, right, expected):
    with tempfile.TemporaryDirectory() as directory:
        paths = [Path(directory) / side for side in ("left", "base", "right")]
        for path, text in zip(paths, (left, base, right)):
            path.write_text(text)
        result = subprocess.run(["git", "merge-file", "-p", *paths],
                                capture_output=True, text=True)
    assert result.returncode == expected, result
    return result.stdout


def merge_notes(path, revisions, assign):
    note = path.read_text()
    left, base, right = [assign(note, revision) for revision in revisions]
    result = merge(left, base, right, 0)
    assert result == note, path
    return result


def test_state_assignments():
    historical = "019a76df5497fd4f5fccd5b374b2ecbae4d56956"
    left, right = f"{historical}^1", f"{historical}^2"
    base = git("merge-base", left, right).stdout.decode().strip()
    rows, assignments, owners = [], [], []
    for rev in (left, base, right):
        source = blob(rev, "proof/Whitefoot/SafetyPremises.lean").decode()
        parts, moved = TOOL["split"]("SafetyPremises", source, {})
        rows.append(re.search(r"- `inOrder`:(.*?)- `overlapped`:", parts["States"], re.S)[1])
        assignment = next(line for line in moved.splitlines(keepends=True) if "value (`WriteGives`," in line)
        assignments.append(assignment)
        owners.append(re.search(r"(#\d+) and (#\d+)\s*$", assignment).groups())
    merge(*assignments, 1)
    assert rows[0] == rows[1] == rows[2]
    assert owners == [("#2180", "#2192"), ("#2180", "#1995"), ("#2187", "#1995")]
    body = merge_notes(NOTES / "BodyReturn.md", owners,
                       lambda note, ids: note.replace("(#2187)", f"({ids[0]})"))
    in_place = merge_notes(NOTES / "InPlaceCall.md", owners,
                           lambda note, ids: note.replace("(#2192)", f"({ids[1]})"))
    assert "`ReturnsGoOn` (#2187)" in body
    assert "`InPlaceCallsDescribed`\n(#2192)" in in_place
    assert "(`ExitSources`, see the body return account)" in rows[0] and "`ExitSources`" in body
    print("019a76df54: shared assignment exits 1; both complete block notes exit 0 with #2187 and #2192")


def test_row_and_call_assignments():
    revisions = ("ffb1849141", "2e2f32c60a", "b4a42e5436")
    sources = [blob(rev, f"{NOTES}.md").decode() for rev in revisions]
    merge(*sources, 2)
    owners = []
    for text in sources:
        evaluation = re.search(r"acts gives it for a row's writes \((#\d+), #2182", text)[1]
        in_place = re.search(r"for theirs \(#2187, (#\d+)\)", text)[1]
        owners.append((evaluation, in_place))
    assert owners == [("#2181", "#2192"), ("#2181", "#1995"), ("#2200", "#1995")]
    evaluation = (NOTES / "RowEvaluation.md").read_text()
    expected = evaluation.replace("#2181", "#2200")
    result = merge(*(evaluation.replace("#2181", ids[0]) for ids in owners), 0)
    assert result == expected
    call = merge_notes(NOTES / "InPlaceCall.md", owners,
                       lambda note, ids: note.replace("(#2192)", f"({ids[1]})"))
    assert "#2200 and #2182" in result and "`InPlaceCallsDescribed`\n(#2192)" in call
    print("#2181: shared note exits 2; both complete block notes exit 0 with #2200 and #2192")


if __name__ == "__main__":
    test_state_assignments()
    test_row_and_call_assignments()
