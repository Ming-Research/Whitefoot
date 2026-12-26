"""Puts the redesigned text, its cases and its verdicts where the active ones are.

Run from the repository's root. It reads `spec/next/`, `tests/conformance/next/`
and the overlay `.github/check-spec-next.py` forms from them:

- `spec/next/kernel-spec.md` and `kernel-appendix.md` replace the two files of
  `spec/`;
- the overlay's lines become `tests/conformance/manifest.jsonl`, keeping the
  `status`, the `doc` and every other field of a line that has one, and its
  annotations become `annotations.jsonl`;
- the cases of `tests/conformance/next/cases` move beside the others, and a
  case the overlay leaves out is deleted, with its files;
- each path of a moved case in a Rust source follows it.

With `--trial` the superseded checker still stands: its grammar table is read
from a copy of the old text, and `spec/next/` and `tests/conformance/next/` stay
for the code that reads them.
"""
import json
import pathlib
import re
import shutil
import subprocess
import sys

TRIAL = sys.argv[1:] == ["--trial"]
ROOT = pathlib.Path(".")
CASES, NEXT = ROOT / "tests/conformance/cases", ROOT / "tests/conformance/next"
MANIFEST, ANNOTATIONS = ROOT / "tests/conformance/manifest.jsonl", ROOT / "tests/conformance/annotations.jsonl"


def script(flag, name):
    out = pathlib.Path(name)
    subprocess.run([sys.executable, ".github/check-spec-next.py", flag, name], check=True, stdout=subprocess.DEVNULL)
    text = out.read_text()
    out.unlink()
    return [json.loads(line) for line in text.splitlines() if line and not line.startswith("#")]


def dump(record):
    return json.dumps(record, ensure_ascii=False, separators=(",", ":")) + "\n"


overlay = script("--overlay", "overlay.tmp")
annotations = script("--annotations", "annotations.tmp")
text = MANIFEST.read_text().splitlines()
head = [line for line in text if line.startswith("#")]
old = {record["id"]: record for record in map(json.loads, (line for line in text if line and not line.startswith("#")))}
docs = {}
for part in sorted((NEXT / "ledger").glob("*.jsonl")) + sorted((NEXT / "ready").glob("*.jsonl")):
    for line in part.read_text().splitlines():
        if line and not line.startswith("#"):
            record = json.loads(line)
            docs[record["id"]] = record.get("why", "")
lines = []
for row in overlay:
    assert not row["owed"], f"{row['id']} owes a verdict"
    record = dict(old.get(row["id"], {"status": "runnable", "doc": docs.get(row["id"], "")}))
    lines.append({"id": row["id"], "rules": row["rules"], "expect": row["expect"],
                  **{key: value for key, value in record.items() if key not in ("id", "rules", "expect")}})
MANIFEST.write_text("".join(line + "\n" for line in head) + "".join(map(dump, lines)))
ANNOTATIONS.write_text("".join(map(dump, annotations)))

kept = {row["id"] for row in overlay}
for case in [*old]:
    if case not in kept:
        path = CASES / case
        shutil.rmtree(path) if path.is_dir() else (CASES / f"{case}.wf").unlink()
for path in sorted((NEXT / "cases").iterdir()):
    (shutil.copytree if path.is_dir() else shutil.copy2)(path, CASES / path.name)
for folder in ("compiler/src", "compiler/tests"):
    for path in (ROOT / folder).rglob("*.rs"):
        source = path.read_text()
        moved = source.replace("tests/conformance/next/cases", "tests/conformance/cases")
        if moved != source and not (TRIAL and path.name == "ledger.rs"):
            path.write_text(moved)

if TRIAL:
    build = ROOT / "compiler/build.rs"
    source = build.read_text()
    changed = source.replace(
        '    let text = std::str::from_utf8(&bytes).expect("the specification is UTF-8");\n',
        '    let text = &fs::read_to_string("../spec/superseded.md").expect("the superseded text");\n')
    assert changed != source
    build.write_text(changed)
    shutil.copy2("spec/kernel-spec.md", "spec/superseded.md")
for name in ("kernel-spec.md", "kernel-appendix.md"):
    shutil.copy2(f"spec/next/{name}", f"spec/{name}")
if not TRIAL:
    shutil.rmtree(NEXT)
    shutil.rmtree("spec/next")
