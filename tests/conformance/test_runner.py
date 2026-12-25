#!/usr/bin/env python3
"""Tests for compiler-independent conformance coverage plumbing."""

import contextlib
import copy
import io
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import runner


ROOT = Path(__file__).resolve().parent.parent.parent
CORE, APPENDIX = runner.ACTIVE_SPEC


def copy_authorities(directory: Path) -> None:
    """Copy the active specification's files, which are their own identity."""
    for part in runner.ACTIVE_SPEC:
        active = directory / part
        active.parent.mkdir(parents=True, exist_ok=True)
        active.write_bytes((ROOT / part).read_bytes())


class ActiveSpecificationTests(unittest.TestCase):
    def test_duplicate_definitions_fail_with_both_locations(self):
        with self.assertRaisesRegex(ValueError, r"line 3: duplicate.*META-1.*line 1"):
            runner.specification_rules("[META-1] rule\n\n[META-1] duplicate\n")

    def test_unknown_reference_fails_at_its_use(self):
        with self.assertRaisesRegex(ValueError, r"line 2: unresolved.*META-2"):
            runner.specification_rules("[META-1] rule\nSee [META-2].\n")

    def test_sub_rule_references_resolve_to_the_exact_anchor(self):
        text = "[ENT-3] rule\n[ENT-3.S1] clause\nSee [ENT-3.S1].\n"
        self.assertEqual(runner.specification_rules(text), {"ENT-3"})
        with self.assertRaisesRegex(ValueError, r"unresolved.*ENT-3.S2"):
            runner.specification_rules(text + "See [ENT-3.S2].\n")

    def test_duplicate_sub_rule_anchor_is_not_another_parent_definition(self):
        with self.assertRaisesRegex(ValueError, r"duplicate.*ENT-3.S1"):
            runner.specification_rules("[ENT-3] rule\n[ENT-3.S1] one\n[ENT-3.S1] two\n")

    def make_repository(self, directory: Path) -> None:
        copy_authorities(directory)
        (directory / "spec").mkdir(exist_ok=True)

    def test_versioned_archive_cannot_change_coverage_authority(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            self.make_repository(directory)
            (directory / "spec" / "kernel-spec-v99.0.md").write_text(
                "[FAKE-1] not authority\n"
            )

            rules, name = runner.spec_rule_ids(directory)

            self.assertEqual(name, "spec/kernel-spec.md + spec/kernel-appendix.md")
            self.assertIn("PROG-2", rules)
            self.assertNotIn("FAKE-1", rules)

    def test_missing_stable_active_specification_fails_closed(self):
        for part in runner.ACTIVE_SPEC:
            with self.subTest(part=str(part)), tempfile.TemporaryDirectory() as temporary:
                directory = Path(temporary)
                self.make_repository(directory)
                (directory / part).unlink()

                with self.assertRaises(FileNotFoundError):
                    runner.spec_rule_ids(directory)

    def test_a_rule_the_appendix_defines_is_a_rule_of_the_specification(self):
        # The appendix's bytes follow the core's, so a rule it defines is a
        # rule of the specification, and a core reference to it resolves.
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            self.make_repository(directory)
            (directory / APPENDIX).write_text("[APX-1] An appendix rule.\n")
            core = directory / CORE
            core.write_bytes(core.read_bytes() + b"\nSee [APX-1].\n")

            rules, _ = runner.spec_rule_ids(directory)

            self.assertIn("APX-1", rules)
            self.assertIn("PROG-2", rules)

    def test_sub_rule_ids_are_recognized(self):
        # Forward compatibility for the migration that introduces `[FAM-N.Sk]`
        # sub-ids: the regex already reads them, so the corpus can cite them
        # the release they exist.
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            self.make_repository(directory)
            active = directory / CORE
            active.write_bytes(active.read_bytes() + b"\n[ENT-3.S10] sub-rule body.\n")

            rules, _ = runner.spec_rule_ids(directory)

            # A sub-id line is an addressable anchor, not a rule: it must not
            # enter the coverage denominator, and a citation of it must fold
            # onto its parent rule.
            self.assertNotIn("ENT-3.S10", rules)
            self.assertIn("ENT-3", rules)
            self.assertEqual(runner.base_rule("ENT-3.S10"), "ENT-3")
            self.assertEqual(runner.base_rule("ENT-3"), "ENT-3")


class ManifestValidationTests(unittest.TestCase):
    def make_repository(self, directory: Path) -> Path:
        copy_authorities(directory)
        cases = directory / "cases"
        cases.mkdir()
        return cases

    def case(self):
        return {
            "id": "sample",
            "rules": ["PROG-2"],
            "expect": {"kind": "accept"},
            "status": "runnable",
            "doc": "Sample structural case.",
        }

    def test_repository_manifest_and_sources_are_consistent(self):
        cases, annotations = runner.load_manifest()
        runner.validate_manifest(cases, annotations)

    def test_paired_source_is_valid(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            cases = self.make_repository(directory)
            (cases / "sample.wf").write_text("")

            runner.validate_manifest([self.case()], [], directory, cases)

    def test_orphan_source_is_rejected(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            cases = self.make_repository(directory)
            (cases / "sample.wf").write_text("")
            (cases / "orphan.wf").write_text("")

            with self.assertRaisesRegex(ValueError, "orphan case sources"):
                runner.validate_manifest([self.case()], [], directory, cases)

    def test_duplicate_case_id_is_rejected(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            cases = self.make_repository(directory)
            (cases / "sample.wf").write_text("")

            with self.assertRaisesRegex(ValueError, "duplicate case ids: sample"):
                runner.validate_manifest([self.case(), self.case()], [], directory, cases)

    def test_missing_case_source_is_rejected(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            cases = self.make_repository(directory)

            with self.assertRaisesRegex(ValueError, "missing case sources: sample.wf"):
                runner.validate_manifest([self.case()], [], directory, cases)

    def test_duplicate_annotation_rule_is_rejected(self):
        annotation = {"rule": "PROG-2", "covered_by": "policy", "reason": "r"}
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            cases = self.make_repository(directory)
            (cases / "sample.wf").write_text("")

            with self.assertRaisesRegex(ValueError, "duplicate annotations: PROG-2"):
                runner.validate_manifest([self.case()], [annotation, dict(annotation)], directory, cases)

    def test_module_form_case_directory_is_a_source(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            cases = self.make_repository(directory)
            (cases / "sample").mkdir()
            (cases / "sample" / "modules.wfg").write_text("pkg: [];\n")
            (cases / "sample" / "module.wfm").write_text("")

            runner.validate_manifest([self.case()], [], directory, cases)
            self.assertEqual(
                sorted(runner.case_sources("sample", cases)),
                ["module.wfm", "modules.wfg"],
            )

    def test_orphan_module_form_directory_is_rejected(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            cases = self.make_repository(directory)
            (cases / "sample.wf").write_text("")
            (cases / "orphan").mkdir()
            (cases / "orphan" / "modules.wfg").write_text("pkg: [];\n")

            with self.assertRaisesRegex(ValueError, "orphan case sources"):
                runner.validate_manifest([self.case()], [], directory, cases)

    def test_reject_rule_must_be_declared_by_case(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            cases = self.make_repository(directory)
            (cases / "sample.wf").write_text("")
            case = self.case()
            case["expect"] = {"kind": "reject", "rule": "TYPE-6"}

            with self.assertRaisesRegex(ValueError, "reject rule"):
                runner.validate_manifest([case], [], directory, cases)

    def test_expectation_fields_must_match_the_declared_kind(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            cases = self.make_repository(directory)
            (cases / "sample.wf").write_text("")
            case = self.case()
            case["expect"] = {"kind": "accept", "run": {"exit": 0}}

            with self.assertRaisesRegex(
                ValueError, "accept expectation fields must be exactly"
            ):
                runner.validate_manifest([case], [], directory, cases)

    def test_unsupported_expectation_requires_a_why(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            cases = self.make_repository(directory)
            (cases / "sample.wf").write_text("")
            case = self.case()
            case["expect"] = {"kind": "unsupported", "why": ""}

            with self.assertRaisesRegex(ValueError, "unsupported expectation requires"):
                runner.validate_manifest([case], [], directory, cases)

    def diagnostic(self, start=1, end=2):
        return {"rule": "GRAM-3", "source_ordinal": 0,
                "byte_start": start, "byte_end": end,
                "expected": ["pure", "reads", "writes"]}

    def test_ordered_diagnostic_schema_rejects_missing_and_extra_evidence(self):
        diagnostic = self.diagnostic()
        self.assertEqual(runner.diagnostic_errors("sample", [diagnostic], ["GRAM-3"]), [])
        for malformed in ([], "GRAM-3", ["GRAM-3"], [{}],
                          [{**diagnostic, "ignored": 1}],
                          [{**diagnostic, "rule": "TYPE-6"}],
                          [{**diagnostic, "byte_start": -1}],
                          [{**diagnostic, "byte_end": 0}],
                          [{**diagnostic, "expected": []}],
                          [{**diagnostic, "expected": ["pure", "pure"]}]):
            with self.subTest(malformed=malformed):
                self.assertTrue(runner.diagnostic_errors("sample", malformed, ["GRAM-3"]))
        self.assertTrue(runner.diagnostic_errors(
            "sample", [self.diagnostic(3, 4), diagnostic], ["GRAM-3"]))

    def test_manifest_admits_diagnostics_but_rejects_a_second_expectation(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            cases = self.make_repository(directory)
            (cases / "sample.wf").write_text("")
            case = self.case()
            case["rules"] = ["GRAM-3"]
            case["expect"] = {"kind": "reject", "diagnostics": [self.diagnostic()]}
            runner.validate_manifest([case], [], directory, cases)
            case["expect"]["rule"] = "GRAM-3"
            with self.assertRaisesRegex(ValueError, "exactly one of rule, diagnostics"):
                runner.validate_manifest([case], [], directory, cases)

    def test_reject_span_is_a_checked_byte_interval(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            cases = self.make_repository(directory)
            (cases / "sample.wf").write_bytes(b"abc")
            case = self.case()
            for span in ({"start": 0, "end": 3}, {"start": 3, "end": 3}):
                case["expect"] = {"kind": "reject", "rule": "PROG-2", "span": span}
                runner.validate_manifest([case], [], directory, cases)
            for span in (
                None, {}, {"start": 0}, {"start": 2, "end": 1},
                {"start": -1, "end": 1}, {"start": True, "end": 1},
                {"start": 0, "end": "1"}, {"start": 0, "end": 4},
                {"start": 0, "end": 1, "file": "sample.wf"},
            ):
                with self.subTest(span=span):
                    case["expect"] = {"kind": "reject", "rule": "PROG-2", "span": span}
                    with self.assertRaisesRegex(ValueError, "span"):
                        runner.validate_manifest([case], [], directory, cases)

    def test_each_malformed_expectation_reports_exactly_its_errors(self):
        # Each fixture is one case and its source, with the exact error lines
        # validate_manifest gives, or none. They pin the checks of a case's
        # rules and EXPECT, which the draft specification's ledger check
        # (.github/check-spec-next.py) shares with the manifest.
        diagnostic = self.diagnostic()
        later = self.diagnostic(3, 4)
        fixtures = [
            ("ordered diagnostics", "file", ["GRAM-3"],
             {"kind": "reject", "diagnostics": [diagnostic, later]}, []),
            ("diagnostics out of order", "file", ["GRAM-3"],
             {"kind": "reject", "diagnostics": [later, diagnostic]},
             ["sample: diagnostics must be in source ordinal and byte order"]),
            ("diagnostics not a list", "file", ["GRAM-3"],
             {"kind": "reject", "diagnostics": "GRAM-3"},
             ["sample: diagnostics must be a nonempty list"]),
            ("a diagnostic without coordinates", "file", ["GRAM-3"],
             {"kind": "reject", "diagnostics": [{"rule": "GRAM-3"}]},
             ["sample: diagnostics[0]: fields must be rule, source_ordinal, byte_start, "
              "byte_end and optional expected",
              "sample: diagnostics[0]: coordinate fields must be nonnegative integers"]),
            ("a diagnostic in the second module source", "modules", ["GRAM-3"],
             {"kind": "reject", "diagnostics": [{**diagnostic, "source_ordinal": 1}]}, []),
            ("a span on a module-form case", "modules", ["PROG-2"],
             {"kind": "reject", "rule": "PROG-2", "span": {"start": 0, "end": 1}},
             ["sample: span requires a single .wf source"]),
            ("a span past the source's end", "file", ["PROG-2"],
             {"kind": "reject", "rule": "PROG-2", "span": {"start": 0, "end": 4}},
             ["sample: span exceeds source byte length"]),
            ("a reject rule missing from rules", "file", ["PROG-2"],
             {"kind": "reject", "rule": "TYPE-6"},
             ["sample: reject rule must appear in case rules"]),
            ("a diagnostic rule missing from rules", "file", ["PROG-2"],
             {"kind": "reject", "diagnostics": [diagnostic]},
             ["sample: diagnostics[0]: reject rule must appear in case rules"]),
            ("an unknown rule id", "file", ["PROG-2", "NOPE-1"], {"kind": "accept"},
             ["sample: unknown rules: NOPE-1"]),
            ("a sub-id citation", "file", ["ENT-3.S7"], {"kind": "accept"}, []),
            ("empty rules", "file", [], {"kind": "accept"},
             ["sample: rules must be a nonempty list"]),
            ("rules not a list", "file", "PROG-2", {"kind": "accept"},
             ["sample: rules must be a nonempty list"]),
            ("an unknown kind", "file", ["PROG-2"], {"kind": "maybe"},
             ["sample: invalid expectation 'maybe'"]),
            ("a run without an integer exit", "file", ["PROG-2"], {"kind": "run", "exit": "0"},
             ["sample: run expectation requires an integer exit"]),
        ]
        for name, form, rules, expect, expected in fixtures:
            with self.subTest(fixture=name), tempfile.TemporaryDirectory() as temporary:
                directory = Path(temporary)
                cases = self.make_repository(directory)
                if form == "file":
                    (cases / "sample.wf").write_bytes(b"abc")
                else:
                    (cases / "sample").mkdir()
                    (cases / "sample" / "modules.wfg").write_text("pkg: [];\n")
                    (cases / "sample" / "module.wfm").write_text("")
                case = self.case()
                case["rules"] = rules
                case["expect"] = expect
                try:
                    runner.validate_manifest([case], [], directory, cases)
                    errors = []
                except ValueError as error:
                    errors = str(error).split("\n  ")[1:]
                self.assertEqual(errors, expected)

    def test_span_is_reject_only_and_single_source_only(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            cases = self.make_repository(directory)
            (cases / "sample.wf").write_bytes(b"abc")
            case = self.case()
            case["expect"] = {"kind": "accept", "span": {"start": 0, "end": 1}}
            with self.assertRaisesRegex(ValueError, "expectation fields"):
                runner.validate_manifest([case], [], directory, cases)
            (cases / "sample.wf").unlink()
            (cases / "sample").mkdir()
            (cases / "sample" / "modules.wfg").write_text("pkg: [];\n")
            case["expect"] = {"kind": "reject", "rule": "PROG-2", "span": {"start": 0, "end": 1}}
            with self.assertRaisesRegex(ValueError, "single .wf source"):
                runner.validate_manifest([case], [], directory, cases)


class ManifestFileTests(unittest.TestCase):
    """Each file holds its own kind of row: cases in the manifest, coverage annotations beside it."""

    CASE = (
        '{"id": "sample", "rules": ["PROG-2"], "expect": {"kind": "accept"}, '
        '"status": "runnable", "doc": "d"}\n'
    )
    ANNOTATION = '{"rule": "PROG-2", "covered_by": "policy", "reason": "r"}\n'

    def load_from(self, manifest_text, annotations_text):
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            manifest = directory / "manifest.jsonl"
            annotations = directory / "annotations.jsonl"
            manifest.write_text(manifest_text)
            annotations.write_text(annotations_text)
            with mock.patch.object(runner, "MANIFEST", manifest), \
                    mock.patch.object(runner, "ANNOTATIONS", annotations):
                return runner.load_manifest()

    def test_each_file_loads_its_own_rows(self):
        cases, annotations = self.load_from(self.CASE, self.ANNOTATION)
        self.assertEqual([case["id"] for case in cases], ["sample"])
        self.assertEqual([annotation["rule"] for annotation in annotations], ["PROG-2"])

    def test_annotation_row_in_the_manifest_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "manifest.jsonl line 2 has no id"):
            self.load_from(self.CASE + self.ANNOTATION, "")

    def test_case_row_in_the_annotations_file_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "annotations.jsonl line 1 has an id"):
            self.load_from(self.CASE, self.CASE)


class ArrangementTests(unittest.TestCase):
    """The invocation arrangement a run case needs (fixtures, argv, stdin,
    redirection). Byte strings are hex so non-UTF-8 argument and path values are
    expressible exactly."""

    def make_repository(self, directory: Path) -> Path:
        copy_authorities(directory)
        cases = directory / "cases"
        cases.mkdir()
        return cases

    def case(self, arrange):
        return {
            "id": "sample",
            "rules": ["PROG-2"],
            "expect": {"kind": "run", "exit": 0},
            "arrange": arrange,
            "status": "runnable",
            "doc": "Sample arranged case.",
        }

    def validate(self, case):
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            cases = self.make_repository(directory)
            (cases / "sample.wf").write_text("")
            runner.validate_manifest([case], [], directory, cases)

    def test_complete_arrangement_is_valid(self):
        self.validate(
            self.case(
                {
                    "argv": ["77f0", "", {"initial": "62"}],
                    "stdin": "0a",
                    "files": [
                        {"path": "61ff", "bytes": ""},
                        {"path": "62", "directory": True},
                        {"path": "63", "link": "62"},
                        {"path": "64", "bytes": {"initial": "63"}},
                    ],
                    "redirect": {"stdout": "combined", "stderr": "combined"},
                }
            )
        )

    def test_argument_bytes_must_be_lowercase_hex(self):
        with self.assertRaisesRegex(ValueError, "argv\\[0\\] must be a lowercase"):
            self.validate(self.case({"argv": ["FF"]}))

    def test_odd_length_byte_string_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "stdin must be a lowercase"):
            self.validate(self.case({"stdin": "abc"}))

    def test_unknown_arrangement_key_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "unknown arrange keys: spawn"):
            self.validate(self.case({"spawn": "reader"}))

    def test_fixture_is_either_a_file_or_a_directory(self):
        with self.assertRaisesRegex(ValueError, "exactly one of bytes, directory"):
            self.validate(self.case({"files": [{"path": "61", "bytes": "", "directory": True}]}))

    def test_fixture_is_not_both_a_link_and_a_file(self):
        with self.assertRaisesRegex(ValueError, "exactly one of bytes, directory, link"):
            self.validate(self.case({"files": [{"path": "61", "bytes": "", "link": "62"}]}))

    def test_link_target_is_nonempty_hex(self):
        with self.assertRaisesRegex(ValueError, "link must not be empty"):
            self.validate(self.case({"files": [{"path": "61", "link": ""}]}))

    def test_initial_relative_bytes_have_only_the_initial_member(self):
        with self.assertRaisesRegex(ValueError, "argv\\[1\\] must be a hex byte string or an object"):
            self.validate(self.case({"argv": ["61", {"initial": "62", "extra": "63"}]}))
        with self.assertRaisesRegex(ValueError, "bytes.initial must be a lowercase"):
            self.validate(self.case({"files": [{"path": "61", "bytes": {"initial": "6"}}]}))

    def test_duplicate_fixture_paths_are_rejected(self):
        with self.assertRaisesRegex(ValueError, "duplicate fixture paths"):
            self.validate(
                self.case({"files": [{"path": "61", "bytes": ""}, {"path": "61", "directory": True}]})
            )

    def test_a_case_that_never_executes_must_not_arrange_an_invocation(self):
        case = self.case({"argv": ["61"]})
        case["expect"] = {"kind": "accept"}

        with self.assertRaisesRegex(ValueError, "only a run case"):
            self.validate(case)


class VerdictMatchingTests(unittest.TestCase):
    def test_diagnostics_match_exact_count_order_coordinates_and_expected_set(self):
        first = {"rule": "GRAM-3", "source_ordinal": 0,
                 "byte_start": 10, "byte_end": 11,
                 "expected": ["pure", "reads", "writes"]}
        second = {"rule": "FORM-1", "source_ordinal": 0,
                  "byte_start": 30, "byte_end": 31}
        expect = {"kind": "reject", "diagnostics": [first, second]}
        self.assertTrue(runner.matches(("reject", [first, second]), expect))
        for reached in ([first], [first, second, second], [second, first],
                        [{**first, "byte_start": 9}, second],
                        [{**first, "expected": ["pure", "reads", "writes", ";"]}, second]):
            with self.subTest(reached=reached):
                self.assertFalse(runner.matches(("reject", reached), expect))
        legacy = {"kind": "reject", "rule": "GRAM-3"}
        self.assertTrue(runner.matches(("reject", [first]), legacy))
        self.assertFalse(runner.matches(("reject", [first, second]), legacy))

    def test_reject_span_requires_the_matching_rule_and_complete_interval(self):
        span = {"start": 12, "end": 40}
        expect = {"kind": "reject", "rule": "PROV-6", "span": span}
        self.assertTrue(runner.matches(("reject", "PROV-6", span), expect))
        for verdict in (
            ("reject", "PROV-6"), ("reject", "PROV-6", None),
            ("reject", "PROV-6", {"start": 20, "end": 26}),
            ("reject", "TYPE-5", span), ("accept",),
        ):
            with self.subTest(verdict=verdict):
                self.assertFalse(runner.matches(verdict, expect))
        self.assertTrue(runner.matches(("reject", "PROV-6"), {"kind": "reject", "rule": "PROV-6"}))

    def test_reject_span_matches_the_single_diagnostic_coordinate_in_the_one_source(self):
        span = {"start": 12, "end": 40}
        expect = {"kind": "reject", "rule": "PROV-6", "span": span}
        diagnostic = {"rule": "PROV-6", "source_ordinal": 0, "byte_start": 12, "byte_end": 40}
        self.assertTrue(runner.matches(("reject", [diagnostic]), expect))
        for reached in (
            [{**diagnostic, "source_ordinal": 1}], [{**diagnostic, "byte_end": 41}],
            [{**diagnostic, "rule": "TYPE-5"}], [diagnostic, diagnostic],
        ):
            with self.subTest(reached=reached):
                self.assertFalse(runner.matches(("reject", reached), expect))

    def test_unsupported_verdict_matches_an_unsupported_expectation(self):
        expect = {"kind": "unsupported", "why": "target qualification"}

        self.assertTrue(runner.matches(("unsupported", "no approved target"), expect))
        self.assertFalse(runner.matches(("accept",), expect))

    def test_unsupported_verdict_still_fails_every_other_expectation(self):
        self.assertFalse(runner.matches(("unsupported", "gap"), {"kind": "accept"}))


class CoverageTests(unittest.TestCase):
    """Coverage measures the corpus against the specification."""

    # Retired: test_a_pending_case_still_supplies_rule_coverage. Its subject, the
    # `pending` status, left the manifest with `xfail` on the owner's ruling of
    # 2026-09-20; every case is runnable, so coverage has no status to ignore.

    def test_the_repository_corpus_covers_every_rule_it_cites(self):
        """The live-corpus half: every rule the manifest cites is a real spec
        rule and reaches the covered set, whatever each case's status is."""
        cases, annotations = runner.load_manifest()
        rules, _, covered, by_case, _, _, _, _ = runner.coverage(cases, annotations)
        cited = {runner.base_rule(rule) for case in cases for rule in case["rules"]}
        self.assertLessEqual(cited, rules)
        self.assertLessEqual(cited, by_case)
        self.assertLessEqual(cited, covered)


class DeclaredVerdictDiffTests(unittest.TestCase):
    """The one population the adapter cannot see: a verdict that moves while
    its manifest row is edited to follow it, leaving the adapter green."""

    BEFORE = (
        '{"id": "a", "rules": ["OP-1"], "expect": {"kind": "reject", "rule": "OP-1"}, '
        '"status": "runnable", "doc": "d"}\n'
        '{"id": "b", "rules": ["FN-2"], "expect": {"kind": "run", "exit": 0}, '
        '"status": "runnable", "doc": "d"}\n'
        '{"id": "c", "rules": ["FN-8"], "expect": {"kind": "accept"}, '
        '"status": "runnable", "doc": "d"}\n'
        '{"rule": "GRAM-6", "covered_by": "policy", "reason": "r"}\n'
    )

    def test_a_moved_citation_is_reported_with_both_sides(self):
        after = self.BEFORE.replace('"rule": "OP-1"}', '"rule": "TYPE-5"}')
        before_map = runner.declared_verdicts(self.BEFORE)
        after_map = runner.declared_verdicts(after)
        moved = [k for k in before_map.keys() & after_map.keys()
                 if before_map[k] != after_map[k]]
        self.assertEqual(moved, ["a"])
        self.assertEqual(before_map["a"]["rule"], "OP-1")
        self.assertEqual(after_map["a"]["rule"], "TYPE-5")

    def test_an_annotation_row_is_not_a_case(self):
        # The GRAM-6 policy row states a rule and no id; reading it as a case
        # would invent a verdict that no case declares.
        self.assertEqual(sorted(runner.declared_verdicts(self.BEFORE)), ["a", "b", "c"])

    def test_a_changed_exit_status_counts_as_a_moved_verdict(self):
        # The whole expectation is compared, not just its rule, so a run case
        # whose expected exit moves is caught with the reject cases.
        after = self.BEFORE.replace('"exit": 0}', '"exit": 1}')
        before_map = runner.declared_verdicts(self.BEFORE)
        after_map = runner.declared_verdicts(after)
        self.assertNotEqual(before_map["b"], after_map["b"])

    def test_an_added_case_makes_the_verdict_command_fail_loudly(self):
        before = runner.declared_verdicts(self.BEFORE)
        after = dict(before)
        after["new"] = {"kind": "accept"}
        original_argv = sys.argv
        original_verdict_diff = runner.verdict_diff
        try:
            sys.argv = ["runner.py", "verdicts", "base"]
            runner.verdict_diff = lambda _revision: (
                before,
                after,
                [],
                [],
                ["new"],
            )
            output = io.StringIO()
            with contextlib.redirect_stdout(output), self.assertRaises(SystemExit) as exit:
                runner.main()
        finally:
            sys.argv = original_argv
            runner.verdict_diff = original_verdict_diff
        self.assertEqual(exit.exception.code, 1)
        self.assertIn("ADDED", output.getvalue())
        self.assertIn("new", output.getvalue())

    def test_an_emptied_case_is_invisible_here_and_that_is_the_limit(self):
        # `b` keeps `run 0` whatever happens to its source. This check compares
        # DECLARED verdicts, so a positive whose subject was deleted -- the
        # emptied class -- produces nothing at all. Asserted rather than
        # documented, so the limit cannot quietly stop being true.
        before_map = runner.declared_verdicts(self.BEFORE)
        after_map = runner.declared_verdicts(self.BEFORE)
        moved = [k for k in before_map.keys() & after_map.keys()
                 if before_map[k] != after_map[k]]
        self.assertEqual(moved, [])


class MergeEnumerationTests(unittest.TestCase):
    """Pairs of single edits to a small manifest, merged by git's union driver.

    The manifest takes merge=union, so git reports no conflict in it. A merged
    manifest must therefore be refused by the loader or the validator, or hold
    exactly the cases and annotations that both edits describe. The expected state
    is computed here from the edits, not by runner code. Each edit is one a branch
    can pass the checks with on its own: a row deletion that keeps its source is
    refused on its own branch, so it is not enumerated here.
    """

    HEADER = "# merge enumeration fixture"
    ANNOTATION_HEADER = "# annotation enumeration fixture"
    ANNOTATION = '{"rule":"PROG-2","covered_by":"fixture","reason":"fixture"}'
    IDS = ("xc0", "xc1", "xc2", "xc3")
    RULES = runner.spec_rule_ids(runner.ROOT)
    VALID_EDITS = [("keep", None), *[("doc", c) for c in IDS],
                   *[("delete_source", c) for c in IDS], ("append", None)]

    @classmethod
    def base(cls, post):
        """post: the annotation row is in annotations.jsonl; otherwise it is still in the manifest."""
        return {"cases": {c: f"doc {c}" for c in cls.IDS},
                "sources": set(cls.IDS),
                "manifest_rows": [] if post else [cls.ANNOTATION],
                "annotations": [cls.ANNOTATION] if post else []}

    @classmethod
    def manifest_text(cls, state):
        rows = [json.dumps({"id": c, "rules": ["FORM-7"],
                            "expect": {"kind": "reject", "rule": "FORM-7"},
                            "status": "runnable", "doc": doc},
                           separators=(",", ":"), ensure_ascii=False)
                for c, doc in sorted(state["cases"].items())]
        return "\n".join([cls.HEADER, *rows, *state["manifest_rows"]]) + "\n"

    @classmethod
    def annotation_text(cls, state):
        return "\n".join([cls.ANNOTATION_HEADER, *state["annotations"]]) + "\n"

    @classmethod
    def apply(cls, state, edit, side):
        kind, target = edit
        state = copy.deepcopy(state)
        if kind == "doc":
            state["cases"][target] = f"[{side}] " + state["cases"][target]
        elif kind == "delete_source":
            del state["cases"][target]
            state["sources"].discard(target)
        elif kind == "append":
            state["cases"][f"xn{side}"] = f"new row from {side}"
            state["sources"].add(f"xn{side}")
        elif kind == "annotation_in":
            state["annotations"].remove(cls.ANNOTATION)
            state["manifest_rows"].append(cls.ANNOTATION)
        elif kind == "annotation_out":
            state["manifest_rows"].remove(cls.ANNOTATION)
            state["annotations"].append(cls.ANNOTATION)
        return state

    @classmethod
    def expected(cls, base, a, b):
        """The state both edits describe, or None when they change one row in different ways."""
        if a[1] is not None and a[1] == b[1]:
            if a[0] == b[0] == "delete_source":
                return cls.apply(base, a, "ours")
            return None
        if a == b and a[0].startswith("annotation"):
            return cls.apply(base, a, "ours")
        return cls.apply(cls.apply(base, a, "ours"), b, "theirs")

    @staticmethod
    def rows(text):
        return sorted(line for line in text.splitlines() if line.strip() and not line.startswith("#"))

    @classmethod
    def key(cls, manifest, annotations, sources):
        return cls.rows(manifest), cls.rows(annotations), sorted(sources)

    @staticmethod
    def union_merge(base, ours, theirs):
        with tempfile.TemporaryDirectory() as directory:
            paths = []
            for name, text in (("ours", ours), ("base", base), ("theirs", theirs)):
                path = Path(directory, name)
                path.write_text(text)
                paths.append(str(path))
            result = subprocess.run(["git", "merge-file", "-p", "--union", *paths],
                                    capture_output=True, text=True, check=False)
        return result.returncode, result.stdout

    def merged_annotations(self, base, ours, theirs):
        # annotations.jsonl takes no merge attribute; no edit here changes it on both sides.
        if ours == theirs or theirs == base:
            return ours
        if ours == base:
            return theirs
        self.fail("both sides changed annotations.jsonl, which no enumerated edit does")

    def accepted(self, manifest, annotations, sources):
        """The merged state if the loader and the validator accept it, else None."""
        # Read when called, not at import: renaming this case must not stop the module loading.
        case_bytes = (runner.CASES / "form7-neg-leading-zero.wf").read_bytes()
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            cases_dir = root / "cases"
            cases_dir.mkdir()
            manifest_path = root / "manifest.jsonl"
            annotations_path = root / "annotations.jsonl"
            manifest_path.write_text(manifest)
            annotations_path.write_text(annotations)
            for source in sources:
                (cases_dir / f"{source}.wf").write_bytes(case_bytes)
            try:
                with mock.patch.object(runner, "MANIFEST", manifest_path), \
                        mock.patch.object(runner, "ANNOTATIONS", annotations_path), \
                        mock.patch.object(runner, "spec_rule_ids", return_value=self.RULES):
                    cases, annots = runner.load_manifest()
                    runner.validate_manifest(cases, annots, cases_dir=cases_dir)
            except ValueError:
                return None
        return self.key(manifest, annotations, sources)

    def merge_pairs(self, base, left, right):
        """Merge each left edit with each right edit; return how many merges were accepted."""
        accepted_count = 0
        base_manifest = self.manifest_text(base)
        base_annotations = self.annotation_text(base)
        for a in left:
            for b in right:
                ours = self.apply(base, a, "ours")
                theirs = self.apply(base, b, "theirs")
                code, manifest = self.union_merge(base_manifest, self.manifest_text(ours),
                                                  self.manifest_text(theirs))
                self.assertEqual(code, 0, f"git reported a conflict in the manifest for {a} and {b}")
                annotations = self.merged_annotations(base_annotations, self.annotation_text(ours),
                                                      self.annotation_text(theirs))
                sources = ((base["sources"] & ours["sources"] & theirs["sources"])
                           | ((ours["sources"] | theirs["sources"]) - base["sources"]))
                merged = self.accepted(manifest, annotations, sources)
                if merged is None:
                    continue
                accepted_count += 1
                expected = self.expected(base, a, b)
                self.assertIsNotNone(expected, f"{a} and {b} change one row in different ways, "
                                               "yet the merge is accepted")
                self.assertEqual(
                    merged,
                    self.key(self.manifest_text(expected), self.annotation_text(expected),
                             expected["sources"]),
                    f"{a} and {b}: the merge is accepted with a state neither edit describes")
        return accepted_count

    def test_valid_edits_merge_to_their_union_or_are_refused(self):
        base = self.base(post=True)
        self.assertIsNotNone(self.accepted(self.manifest_text(base), self.annotation_text(base),
                                           base["sources"]),
                             "the fixture base must pass the loader and the validator")
        accepted = self.merge_pairs(base, self.VALID_EDITS, self.VALID_EDITS)
        self.assertGreater(accepted, 0)
        self.assertLess(accepted, len(self.VALID_EDITS) ** 2)

    def test_moving_an_annotation_row_into_the_manifest_is_never_accepted(self):
        base = self.base(post=True)
        moved = [("annotation_in", None)]
        self.assertEqual(self.merge_pairs(base, moved, self.VALID_EDITS), 0)
        self.assertEqual(self.merge_pairs(base, self.VALID_EDITS, moved), 0)
        self.assertEqual(self.merge_pairs(base, moved, moved), 0)

    def test_moving_an_annotation_row_out_of_the_manifest_merges_to_the_moved_state(self):
        base = self.base(post=False)
        moved = [("annotation_out", None)]
        accepted = (self.merge_pairs(base, moved, self.VALID_EDITS)
                    + self.merge_pairs(base, self.VALID_EDITS, moved))
        self.assertGreater(accepted, 0)


if __name__ == "__main__":
    unittest.main()
