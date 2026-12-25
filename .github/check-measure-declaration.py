#!/usr/bin/env python3
"""Check that each measurement `wf-agents.toml` declares can run, and that no workflow names its machine.

The wf-agents engine runs a measurement `[ci.measure.<name>]` by dispatching the workflow its declaration names, with
the inputs the declaration lists, on a machine it picks from the declaration's `runners`; the workflow times the file
`measure/<name>`. A declaration with no such file, a workflow that does not take an input the engine sends (GitHub
refuses the dispatch), or a machine a workflow names by its label (so that a push or a pull request could put a job on
a machine the engine empties for a measurement) would fail only when someone names the measurement. This check reads
the declaration and the files and fails for each of them:

  * `measure/<name>` is a file, and every file of `measure/` is declared;
  * the declaration's `workflow` is a file of `.github/workflows/` and declares, under `workflow_dispatch`, every
    input the declaration's `inputs` and `open` list, and a workflow with `publish_details` gets the engine deadline;
  * `runners` is a non-empty list, `resolution` is a table (empty where no metric decides) naming only declared
    `metrics`, and `reference` and `twin` are `sides`;
  * no workflow's `runs-on` or `runner` value names a machine a measurement declares (any `runners` entry other than
    `github`);
  * no workflow writes a reserved machine's label outside a comment, in any case and on any line, except the one
    workflow reserved for it, and no `runners` list of the declaration holds one. The 14900K's runner group admits only
    `lean-14900k-trial.yml`; this catches a mistaken use before it is merged. Its old label `14900k` has no workflow.

Only the structure is read: whether a measurement's script times what it should is the work of the runs that exercise
it. Needs Python 3.11 for `tomllib`.
"""

from pathlib import Path
import re
import sys
import tempfile
import unittest

try:
    import tomllib
except ModuleNotFoundError:  # pragma: no cover - the CI machines have it
    print("check-measure-declaration: Python 3.11 or later is needed for tomllib", file=sys.stderr)
    sys.exit(2)

DECLARATION = Path("wf-agents.toml")
WORKFLOWS = Path(".github/workflows")
MEASURE = Path("measure")
# A machine the engine does not dispatch to by label: GitHub's own.
HOSTED = {"github"}
# A reserved machine's labels, in lower case, and the one workflow that may write each, or None for none. GitHub matches
# labels without regard to case.
RESERVED = {"14900k": None, "lean-14900k": "lean-14900k-trial.yml"}


def dispatch_inputs(text):
    """The names of the inputs a workflow's `workflow_dispatch` takes, read from the layout the workflows use."""
    names = []
    inside = False
    in_inputs = False
    for line in text.splitlines():
        stripped = line.strip()
        if not stripped or stripped.startswith("#"):
            continue
        indent = len(line) - len(line.lstrip())
        if indent == 0:
            inside = False
            in_inputs = False
        if re.match(r"^  workflow_dispatch:", line):
            inside = True
            in_inputs = False
            continue
        if indent <= 2:
            inside = False
            in_inputs = False
            continue
        if not inside:
            continue
        if indent == 4:
            in_inputs = stripped.startswith("inputs:")
            continue
        if in_inputs and indent == 6:
            match = re.match(r"^([A-Za-z_][\w-]*):", stripped)
            if match:
                names.append(match[1])
    return names


def machine_words(text):
    """The words of every `runs-on:` and `runner:` value of a workflow, with the lines they sit on."""
    found = []
    for number, line in enumerate(text.splitlines(), 1):
        code = line.split("#", 1)[0]
        match = re.search(r"\b(?:runs-on|runner):\s*(.*)$", code)
        if match:
            for word in re.findall(r"[A-Za-z0-9._-]+", match[1]):
                found.append((number, word))
    return found


def reserved_words(text):
    """The reserved labels a workflow writes outside comments, with the lines they sit on."""
    found = []
    for number, line in enumerate(text.splitlines(), 1):
        for word in re.findall(r"[A-Za-z0-9._-]+", line.split("#", 1)[0]):
            if word.rstrip(".").lower() in RESERVED:
                found.append((number, word.rstrip(".")))
    return found


def check(root):
    """The problems found, each a line of text."""
    problems = []
    declaration = tomllib.loads((root / DECLARATION).read_text())
    measures = declaration.get("ci", {}).get("measure", {})
    machines = set()
    for name, table in sorted(measures.items()):
        where = f"[ci.measure.{name}]"
        if not (root / MEASURE / name).is_file():
            problems.append(f"{where}: there is no file {MEASURE / name}")
        runners = table.get("runners")
        if not isinstance(runners, list) or not runners or not all(isinstance(r, str) for r in runners):
            problems.append(f"{where}: `runners` is not a non-empty list of names")
        else:
            machines |= set(runners) - HOSTED
        workflow = table.get("workflow")
        path = root / WORKFLOWS / str(workflow)
        if not workflow or not path.is_file():
            problems.append(f"{where}: its workflow {workflow!r} is no file of {WORKFLOWS}")
        else:
            taken = set(dispatch_inputs(path.read_text()))
            inputs = table.get("inputs", {})
            wanted = set(inputs) | set(table.get("open", []))
            for missing in sorted(wanted - taken):
                problems.append(f"{where}: {workflow} takes no input `{missing}` under workflow_dispatch")
            if "publish_details" in taken and inputs.get("deadline_ms") != "{deadline_ms}":
                problems.append(f'{where}: {workflow} publishes details and needs `deadline_ms = "{{deadline_ms}}"` in inputs')
        metrics = set(table.get("metrics", {}))
        resolution = table.get("resolution")
        if not isinstance(resolution, dict):
            problems.append(f"{where}: `resolution` is not a table; an empty one says no metric decides")
            resolution = {}
        for metric in sorted(set(resolution) - metrics):
            problems.append(f"{where}: `resolution` names {metric}, which is no metric")
        sides = table.get("sides", [])
        for key in ("reference", "twin"):
            if table.get(key) not in sides:
                problems.append(f"{where}: `{key}` {table.get(key)!r} is none of the sides {sides}")
    for name, table in sorted(declaration.get("ci", {}).items()):
        for where, entry in [(name, table)] if name != "measure" else [(f"measure.{n}", t) for n, t in table.items()]:
            for runner in entry.get("runners", []) if isinstance(entry, dict) else []:
                if str(runner).lower() in RESERVED:
                    problems.append(f"[ci.{where}]: `runners` lists `{runner}`, a reserved machine")
    declared = {path.name for path in (root / MEASURE).glob("*") if path.is_file()} if (root / MEASURE).is_dir() else set()
    for orphan in sorted(declared - set(measures)):
        problems.append(f"{MEASURE / orphan}: no [ci.measure.{orphan}] declares it")
    for workflow in sorted((root / WORKFLOWS).glob("*.y*ml")):
        text = workflow.read_text()
        for number, word in reserved_words(text):
            if workflow.name != RESERVED[word.lower()]:
                problems.append(f"{workflow.relative_to(root)}:{number}: writes `{word}`, the label of a reserved machine")
        for number, word in machine_words(text):
            if word in machines:
                problems.append(f"{workflow.relative_to(root)}:{number}: names the machine `{word}`, which only the engine dispatches to")
    return problems


def main(root):
    problems = check(root)
    for problem in problems:
        print(f"check-measure-declaration: {problem}", file=sys.stderr)
    if not problems:
        print("measure declarations: each has its script and its workflow's inputs, and no workflow names a measurement or reserved machine")
    return int(bool(problems))


GOOD_DECLARATION = """
[ci.fast]
workflow = "fast.yml"
runners = ["bigbox"]

[ci.measure.alpha]
workflow = "measure.yml"
runners = ["nuc"]
sides = ["base", "twin", "candidate"]
reference = "base"
twin = "twin"
resolution = { wall = 0.02 }
inputs = { commit = "{commit}", runner = "{runner}", measure = "alpha", deadline_ms = "{deadline_ms}" }
open = ["arguments", "publish_details"]
metrics = { wall = "s", cpu = "s" }
"""
GOOD_MEASURE_WORKFLOW = """name: measure
run-name: measure ${{ inputs.runner }}
on:
  workflow_dispatch:
    inputs:
      commit:
        required: true
      runner:
        required: true
      measure:
        required: true
      # What the request asks.
      arguments:
        required: false
      publish_details:
        required: false
      deadline_ms:
        required: false
jobs:
  measure:
    runs-on: [self-hosted, "${{ inputs.runner }}"]
"""
GOOD_FAST_WORKFLOW = """name: fast
on:
  workflow_dispatch:
    inputs:
      runner:
        required: false
        default: 'bigbox'
jobs:
  fast:
    runs-on: [self-hosted, "${{ inputs.runner }}"]
"""


class DeclarationTests(unittest.TestCase):
    def tree(self, declaration=GOOD_DECLARATION, measure=GOOD_MEASURE_WORKFLOW, scripts=("alpha",), extra=None):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        root = Path(directory.name)
        (root / WORKFLOWS).mkdir(parents=True)
        (root / MEASURE).mkdir()
        (root / DECLARATION).write_text(declaration)
        (root / WORKFLOWS / "measure.yml").write_text(measure)
        (root / WORKFLOWS / "fast.yml").write_text(GOOD_FAST_WORKFLOW)
        for script in scripts:
            (root / MEASURE / script).write_text("true\n")
        for name, text in (extra or {}).items():
            (root / WORKFLOWS / name).write_text(text)
        return root

    def test_a_declaration_with_its_files_is_clear(self):
        self.assertEqual(check(self.tree()), [])

    def test_a_declaration_without_its_script_is_refused(self):
        problems = check(self.tree(scripts=()))
        self.assertEqual(len(problems), 1)
        self.assertIn("there is no file measure/alpha", problems[0])

    def test_a_script_without_its_declaration_is_refused(self):
        problems = check(self.tree(scripts=("alpha", "beta")))
        self.assertEqual(len(problems), 1)
        self.assertIn("measure/beta: no [ci.measure.beta]", problems[0])

    def test_an_input_the_workflow_does_not_take_is_refused(self):
        problems = check(self.tree(measure=GOOD_MEASURE_WORKFLOW.replace("      measure:\n        required: true\n", "")))
        self.assertEqual(len(problems), 1)
        self.assertIn("takes no input `measure`", problems[0])

    def test_an_open_input_the_workflow_does_not_take_is_refused(self):
        problems = check(self.tree(measure=GOOD_MEASURE_WORKFLOW.replace("      arguments:\n        required: false\n", "")))
        self.assertEqual(len(problems), 1)
        self.assertIn("takes no input `arguments`", problems[0])

    def test_a_publishing_measurement_requires_the_engine_deadline(self):
        mapping = ', deadline_ms = "{deadline_ms}"'
        for wrong in ("", ', deadline_ms = "1700000000000"'):
            with self.subTest(mapping=wrong):
                declaration = GOOD_DECLARATION.replace(mapping, wrong)
                self.assertEqual(check(self.tree(declaration=declaration)), [
                    "[ci.measure.alpha]: measure.yml publishes details and needs `deadline_ms = \"{deadline_ms}\"` in inputs",
                ])

    def test_a_missing_workflow_is_refused(self):
        problems = check(self.tree(declaration=GOOD_DECLARATION.replace('"measure.yml"', '"absent.yml"')))
        self.assertEqual(len(problems), 1)
        self.assertIn("is no file", problems[0])

    def test_a_workflow_that_names_the_machine_is_refused(self):
        named = "name: other\non:\n  push:\njobs:\n  job:\n    runs-on: [self-hosted, nuc]\n"
        problems = check(self.tree(extra={"other.yml": named}))
        self.assertEqual(len(problems), 1)
        self.assertIn("other.yml:6: names the machine `nuc`", problems[0])
        runner = "name: other\non:\n  workflow_dispatch:\n    inputs:\n      runner:\n        default: nuc\njobs:\n  job:\n    runs-on: ubuntu\n    env:\n      runner: nuc\n"
        self.assertEqual(len(check(self.tree(extra={"other.yml": runner}))), 1)

    def test_a_comment_or_a_longer_word_does_not_name_the_machine(self):
        text = "name: other\non: push\njobs:\n  job:\n    # runs-on: nuc\n    runs-on: ubuntu-24.04  # not nuc\n    env:\n      note: nucleus\n"
        self.assertEqual(check(self.tree(extra={"other.yml": text})), [])
        text = "name: other\non: push\njobs:\n  job:\n    runs-on: [self-hosted, nucleus]\n"
        self.assertEqual(check(self.tree(extra={"other.yml": text})), [])

    def test_a_reserved_machine_is_refused_in_any_other_workflow(self):
        head = "name: other\non: push\njobs:\n  job:\n"
        forms = {
            "a list": "    runs-on: [self-hosted, lean-14900k]\n",
            "a group block": "    runs-on:\n      group: lean-14900k\n",
            "a labels block": "    runs-on:\n      labels:\n        - lean-14900k\n",
            "the old label": "    runs-on: [self-hosted, 14900k]\n",
            "upper case": "    runs-on: [self-hosted, Lean-14900K]\n",
        }
        for form, text in forms.items():
            with self.subTest(form=form):
                problems = check(self.tree(extra={"other.yml": head + text}))
                self.assertEqual(len(problems), 1, problems)
                self.assertIn("reserved", problems[0])

    def test_the_trial_workflow_and_a_comment_may_name_the_reserved_machine(self):
        trial = "name: trial\non:\n  workflow_dispatch:\njobs:\n  job:\n    runs-on:\n      group: lean-14900k\n      labels: [lean-14900k]\n"
        other = "name: other\non: push\njobs:\n  job:\n    # not lean-14900k\n    runs-on: ubuntu-24.04  # nor 14900k\n    env:\n      file: lean-14900k-trial.yml\n"
        self.assertEqual(check(self.tree(extra={"lean-14900k-trial.yml": trial, "other.yml": other})), [])
        old = trial.replace("labels: [lean-14900k]", "labels: [14900k]")
        self.assertEqual(len(check(self.tree(extra={"lean-14900k-trial.yml": old}))), 1)

    def test_a_declaration_that_lists_a_reserved_machine_is_refused(self):
        problems = check(self.tree(declaration=GOOD_DECLARATION.replace('runners = ["nuc"]', 'runners = ["nuc", "lean-14900k"]')))
        self.assertEqual(len(problems), 1, problems)
        self.assertIn("reserved", problems[0])

    def test_a_resolution_without_its_metric_is_refused(self):
        problems = check(self.tree(declaration=GOOD_DECLARATION.replace("resolution = { wall", "resolution = { total")))
        self.assertEqual(len(problems), 1)
        self.assertIn("names total", problems[0])

    def test_a_missing_resolution_is_refused_and_an_empty_one_is_clear(self):
        problems = check(self.tree(declaration=GOOD_DECLARATION.replace("resolution = { wall = 0.02 }\n", "")))
        self.assertEqual(len(problems), 1)
        self.assertIn("`resolution` is not a table", problems[0])
        self.assertEqual(check(self.tree(declaration=GOOD_DECLARATION.replace("{ wall = 0.02 }", "{}"))), [])

    def test_no_runners_is_refused(self):
        problems = check(self.tree(declaration=GOOD_DECLARATION.replace('runners = ["nuc"]', "runners = []")))
        self.assertEqual(len(problems), 1)
        self.assertIn("`runners`", problems[0])

    def test_the_inputs_are_read_from_the_dispatch_block_only(self):
        text = "on:\n  push:\n    inputs:\n      stray:\n        required: true\n  workflow_dispatch:\n    inputs:\n      one:\n        required: true\n      two:\n        required: false\njobs:\n  j:\n    inputs:\n      later:\n"
        self.assertEqual(dispatch_inputs(text), ["one", "two"])


if __name__ == "__main__":
    if sys.argv[1:] == ["--self-test"]:
        unittest.main(argv=[sys.argv[0]])
    else:
        sys.exit(main(Path(__file__).resolve().parent.parent))
