"""Tests of the installed command. No toolchain, user scope or network needed."""

import json
import os
from pathlib import Path
import re
import runpy
import shlex
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import Mock, patch
import xml.etree.ElementTree as ET


SCRIPT = Path(__file__).with_name("direct-check")
direct = runpy.run_path(str(SCRIPT))
REQUEST = dict(repository="wf-checks/org/project.git",
               installation="00000000-0000-0000-0000-000000000001", work=1, attempt=1,
               call="b" * 32, commit="e" * 40, base="a" * 40,
               checks=["proof"], tests=[], seconds=30, test_seconds=None)


class Direct(unittest.TestCase):
    def test_bad_input_still_gives_one_document(self):
        for key in ("repository", "work", "installation", "commit", "call", "base"):
            with self.subTest(key=key), tempfile.TemporaryDirectory() as root:
                request = dict(REQUEST, **{key: "../wrong<&"})
                result = subprocess.run([sys.executable, SCRIPT, "run"],
                                        env=dict(os.environ, WF_DIRECT_ROOT=root),
                                        input=json.dumps(request),
                                        text=True, stdout=subprocess.PIPE)
                self.assertNotEqual(result.returncode, 0)
                reply = ET.fromstring(result.stdout)
                self.assertIn(key, reply.findtext(".//error"))
                self.assertEqual([(p.get("name"), p.get("value")) for p in reply.findall("./properties/property")],
                                 [("wf.deferred", "0"), ("wf.call", request["call"]),
                                  ("wf.commit", request["commit"])])
                self.assertFalse(list(Path(root).iterdir()))

    def test_reach_uses_the_gate_and_proof_scopes_at_the_requested_base(self):
        checks = direct["reach_checks"]
        workflow = (SCRIPT.parent / "workflows/proof.yml").read_text().replace("\\\n", " ")
        scope = re.search(r'git diff-tree -r --quiet "\$base" HEAD -- (.*?); then', workflow)
        paths = shlex.split(scope[1])
        for path, expected in (("proof/Whitefoot.lean", ["static", "proof"]),
                               ("tests/conformance/manifest.jsonl", ["corpus", "runtime", "static", "unit", "proof"]),
                               ("compiler/src/lib.rs", ["corpus", "runtime", "static", "unit"]),
                               ("docs/guide/README.md", ["corpus", "static"])):
            def matrix(args):
                self.assertEqual(args[-2:], ["--changed", REQUEST["base"]])
                return subprocess.check_output(args[:-1], input=path + "\n", text=True, cwd=SCRIPT.resolve().parents[1])

            def diff(*args):
                self.assertEqual(args[4:7], (REQUEST["base"], "HEAD", "--"))
                self.assertEqual(list(args[7:]), paths)
                return path if any(path == p or path.startswith(p + "/") for p in paths) else ""

            with self.subTest(path=path), patch.dict(checks.__globals__, {"command": matrix, "git": diff}):
                self.assertEqual(checks(REQUEST["base"]), expected)

    def test_lean_peak_identifies_the_module(self):
        with tempfile.TemporaryDirectory() as tmp:
            proc = Path(tmp)
            task = proc / "31"
            task.mkdir()
            (task / "cmdline").write_bytes(b"lean\0/w/proof/Whitefoot/A.lean\0--json\0")
            for name, peak, over in (("lake", 13, False), ("lean", 12, False), ("lean", 13, True)):
                (task / "status").write_text(f"Name:\t{name}\nVmHWM:\t{peak * 1024**2} kB\n")
                state = {}
                message = direct["lean_over_limit"](12, state, proc)
                if over:
                    self.assertIn("Whitefoot/A.lean", message)
                    self.assertIn("12 GiB", message)
                else:
                    self.assertIsNone(message)
                    if name == "lean":
                        self.assertIn("Whitefoot/A.lean", state["last_lean"])
            (task / "cmdline").write_bytes(b"lean\0--stdin\0")
            self.assertIn("Whitefoot/A.lean", direct["lean_over_limit"](
                10, {"building": "Whitefoot/A.lean"}, proc))

    @unittest.skipUnless(sys.platform == "linux", "Linux user scopes")
    def test_scope_bounds(self):
        sandbox = direct["sandbox"]
        tree = SCRIPT.resolve().parents[1]
        with patch.dict(sandbox.__globals__, {"MAIN": tree}):
            for reach, weight, memory in ((False, 100, 10), (True, 20, 28)):
                args = sandbox(tree, tree, 3, True, reach)
                self.assertIn(f"CPUWeight={weight}", args)
                self.assertIn(f"MemoryMax={memory}G", args)
                self.assertIn("MemorySwapMax=0", args)
                self.assertIn("OOMPolicy=continue", args)
                self.assertIn("--unshare-all", args)

    def test_xml_preserves_diagnostics(self):
        root = direct["document"](3)
        direct["error"](root, "tests", "<file>:1:2\n\x00A & B")
        read = ET.fromstring(direct["xml"](root))
        self.assertEqual(read.find(".//property").attrib, {"name": "wf.deferred", "value": "3"})
        self.assertEqual(read.findtext(".//error"), "<file>:1:2\n�A & B")
        self.assertIsNone(read.find(".//testcase"))

    def test_reach_replays_a_failed_call_and_uses_base_even_after_a_proof_pass(self):
        run = direct["run"]
        build = Mock(side_effect=RuntimeError("setup"))
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            (work / "proof").write_text("f" * 40)
            request = dict(REQUEST, checks=[])
            with patch.dict(run.__globals__, {"build": build}):
                first = run(request, None, work, reach=True)
                self.assertEqual(first[0], 1)
                self.assertEqual(first, run(request, None, work, reach=True))
                build.assert_called_once()
                asked = build.call_args.args[0]
                self.assertEqual(asked["since"], request["base"])
                self.assertTrue(asked["reach"])
                self.assertEqual((work / "proof").read_text(), "f" * 40)
                self.assertEqual(ET.fromstring(first[1]).findtext(".//error"), "setup")

    def test_reach_preserves_binary_and_test_names(self):
        read = direct["compiler_results"]
        with patch.dict(read.__globals__, {"HELPERS": SCRIPT.resolve().parent}):
            log = ("     Running unittests src/lib.rs (target/gate/deps/whitefoot-0a1b)\n"
                   "test graph::tests::read ... ok <0.012s>\n"
                   "test result: ok. 1 passed\n")
            unit, = read("unit", log, "success")
            self.assertEqual(unit.get("name"), "unittests src/lib.rs")
            self.assertEqual(unit.find("testcase").get("name"), "graph::tests::read")
            self.assertEqual(unit.find("testcase").get("time"), "0.012")
            failed, = read("unit", "error: cannot build\n", "failure")
            self.assertIsNotNone(failed.find("error"))
            self.assertIsNone(failed.find("testcase"))

    def test_whole_walk_is_skipped_and_shell_text_is_data(self):
        tests = direct["tests"]
        walk = "conformance::adapter::the_corpus_reaches_its_declared_verdict_through_the_ordinary_compiler_path"
        with tempfile.TemporaryDirectory() as tmp, patch.dict(tests.__globals__, {
                "HELPERS": SCRIPT.resolve().parent}):
            marker = Path(tmp) / "marker"
            suites = tests({"tests": [walk, f'"; touch {marker}; echo "', "$(exit 1)"]},
                           Path(tmp) / "selection")
            self.assertFalse(marker.exists())
            self.assertEqual(len(suites), 1)
            case, = suites[0].findall("testcase")
            self.assertEqual(case.get("name"), walk)
            self.assertIn("conformance/<id>", case.find("skipped").get("message"))

    def test_build_timeout_names_the_selected_rust_sources(self):
        self.assertEqual(direct["test_sources"](["--lib", "--bin=whitefootc", "--test=corpus"]),
                         "compiler/src/lib.rs, compiler/src/bin/whitefootc.rs, compiler/tests/corpus.rs")

    def test_timeout_prefers_lean_sources_and_names_running_tests(self):
        with tempfile.TemporaryDirectory() as tmp:
            proc = Path(tmp)
            (proc / "31").mkdir()
            args = proc / "31/cmdline"
            args.write_bytes(b"lean\0Whitefoot/A.lean\0-o\0Whitefoot/A.c\0")
            self.assertEqual(direct["compiling"]({}, proc), "Whitefoot/A.lean")
            args.write_bytes(b"/w/compiler/target/gate/deps/whitefoot-abcd\0-Z\0")
            self.assertIn("whitefoot-abcd", direct["compiling"]({}, proc))

    def test_diamond_counts_only_importers_outside_the_build(self):
        graph = {"Whitefoot": {"Whitefoot.A", "Whitefoot.B", "Whitefoot.C", "Whitefoot.D"},
                 "Whitefoot.A": set(), "Whitefoot.B": {"Whitefoot.A"},
                 "Whitefoot.C": {"Whitefoot.A"}, "Whitefoot.D": {"Whitefoot.B", "Whitefoot.C"},
                 "StandardAxioms": {"Whitefoot"}}
        self.assertEqual(direct["plan"](graph, {"Whitefoot.A"}, set()), 5)
        self.assertEqual(direct["plan"](graph, {"Whitefoot.A", "Whitefoot.D"}, set()), 2)

    def test_roots_and_deleted_imports(self):
        with self.assertRaisesRegex(ValueError, "not imported by Fixtures"):
            direct["plan"]({"Fixtures.A": set()}, {"Fixtures.A"}, set())
        with self.assertRaisesRegex(ValueError, "no build target"):
            direct["plan"]({"Stray": set()}, {"Stray"}, set())
        with self.assertRaisesRegex(ValueError, "still imports deleted"):
            direct["plan"]({"Runs": {"RunChecks.A"}}, set(), {"RunChecks.A"})
        with self.assertRaisesRegex(ValueError, "deleted build target"):
            direct["plan"]({}, set(), {"Coverage"})

    def test_deadline_preserves_the_file_even_when_a_pipe_stays_open(self):
        run = direct["run"]
        with tempfile.TemporaryDirectory() as tmp, patch.dict(run.__globals__, {
                "ROOT": Path(tmp), "MAIN": Path(tmp), "sandbox": lambda *_: ["box"]}):
            work = Path(tmp) / "work"
            (work / "tree").mkdir(parents=True)
            with patch("subprocess.Popen") as box:
                proc = box.return_value
                proc.communicate.side_effect = subprocess.TimeoutExpired(
                    "box", 295, stderr=b"proof build of Whitefoot/A.lean")
                status, xml = run(REQUEST.copy(), None, work)
                self.assertEqual(status, 1)
                self.assertIn("Whitefoot/A.lean", ET.fromstring(xml).findtext(".//error"))
                proc.kill.assert_called_once()
                proc.wait.assert_not_called()
                proc.communicate.side_effect = subprocess.TimeoutExpired(
                    "box", 295, output=b'<testsuites><properties><property name="wf.deferred" value="0"/>'
                    b'</properties><testsuite name="checks">'
                    b'<testcase name="proof"><failure>timeout in A.lean</failure></testcase>'
                    b'</testsuite></testsuites>')
                status, xml = run(dict(REQUEST, call="d" * 32), None, work)
                self.assertEqual(status, 1)
                self.assertEqual(ET.fromstring(xml).findtext(".//failure"), "timeout in A.lean")
                self.assertFalse((work / "proof").exists())

    def test_last_passing_proof_and_replay(self):
        run = direct["run"]
        with tempfile.TemporaryDirectory() as tmp, patch.dict(run.__globals__, {
                "ROOT": Path(tmp), "MAIN": Path(tmp), "sandbox": lambda *_: ["box"]}):
            work = Path(tmp) / "work"
            (work / "tree").mkdir(parents=True)
            with patch("subprocess.Popen") as box:
                proc = box.return_value
                proc.returncode = 0
                def response(body):
                    proc.communicate.return_value = (
                        '<testsuites><properties><property name="wf.deferred" value="4"/></properties>'
                        '<testsuite name="checks"><testcase name="proof">'
                        + body + '</testcase></testsuite></testsuites>', "")
                response("<failure>bad</failure>")
                first = run(REQUEST.copy(), None, work)
                self.assertEqual(first[0], 1)
                self.assertEqual([(p.get("name"), p.get("value")) for p in
                                  ET.fromstring(first[1]).findall("./properties/property")],
                                 [("wf.deferred", "4"), ("wf.call", REQUEST["call"]),
                                  ("wf.commit", REQUEST["commit"])])
                self.assertFalse((work / "proof").exists())
                self.assertEqual(first, run(REQUEST.copy(), None, work))
                box.assert_called_once()
                response("")
                run(dict(REQUEST, call="c" * 32), None, work)
                self.assertEqual((work / "proof").read_text(), REQUEST["commit"])
                run(dict(REQUEST, call="d" * 32, commit="f" * 40), None, work)
                self.assertEqual(json.loads(proc.communicate.call_args.args[0])["since"], REQUEST["commit"])

    def test_remove_is_scoped_and_repeatable(self):
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp) / REQUEST["repository"]
            subprocess.run(["git", "init", "-q", "--bare", repo], check=True)
            def git(*args):
                return subprocess.check_output(["git", "-C", repo, *args], input=b"").decode().strip()
            obj = git("hash-object", "-w", "--stdin")
            prefix = "refs/wf/" + REQUEST["installation"] + "/"
            for n in ("1", "10"):
                git("update-ref", prefix + n + "/" + obj, obj)
            work = Path(tmp) / "work"
            work.mkdir()
            for _ in range(2):
                direct["remove"](repo, work, prefix + "1/")
            self.assertFalse(work.exists())
            self.assertEqual(git("for-each-ref", "--format=%(refname)"), prefix + "10/" + obj)

    @unittest.skipUnless(sys.platform == "linux", "Linux directory exchange")
    def test_main_exchanges_finished_directory_and_keeps_works_out(self):
        promote = direct["promote"]
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            main = root / "main"
            with patch.dict(promote.__globals__, {"ROOT": root, "MAIN": main}):
                for revision in (REQUEST["base"], REQUEST["commit"]):
                    finished = root / "finished"
                    finished.mkdir()
                    inode = finished.stat().st_ino
                    promote(revision, finished)
                    self.assertEqual(main.stat().st_ino, inode)
                    self.assertFalse(finished.exists())
                    self.assertEqual((main / ".wf-revision").read_text(), revision)
                work = root / "works" / "tree"
                work.mkdir(parents=True)
                with self.assertRaises(ValueError):
                    promote(REQUEST["commit"], work)


if __name__ == "__main__":
    unittest.main()
