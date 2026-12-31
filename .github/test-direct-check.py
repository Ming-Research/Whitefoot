"""Tests of the installed command. No toolchain, user scope or network needed."""

import fcntl
import json
import os
from pathlib import Path
import re
import runpy
import shlex
import subprocess
import sys
import tempfile
import time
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
            # A whole check lands everyone's work: at a tenth of a direct check's weight one got a single core.
            for kind, weight, memory in (({}, 100, 10), (dict(reach=True), 20, 28), (dict(whole=True), 100, 64),
                                         (dict(warm=True), 2, 28)):
                args = sandbox(tree, tree, 3, **kind)
                self.assertIn(f"CPUWeight={weight}", args)
                self.assertIn(f"MemoryMax={memory}G", args)
                self.assertIn("MemorySwapMax=0", args)
                self.assertIn("OOMPolicy=continue", args)
                self.assertIn("--unshare-all", args)
                pos = args.index("--ro-bind-fd")
                self.assertEqual(args[pos+1:pos+3], ["3", "/main"])
                self.assertNotIn("Delegate=yes", args)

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
                self.assertEqual(first[0], 124)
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
        pending = direct["plan"](graph, {"Whitefoot.A"}, set())
        self.assertEqual(len(pending), 5)
        self.assertEqual(direct["plan"](graph, set(), set(), pending), pending)
        self.assertEqual(len(direct["plan"](graph, {"Whitefoot.D"}, set(), pending)), 2)
        self.assertEqual(len(direct["plan"](graph, {"Whitefoot.A", "Whitefoot.D"}, set())), 2)

    def test_roots_and_deleted_imports(self):
        with self.assertRaisesRegex(ValueError, "not imported by Fixtures"):
            direct["plan"]({"Fixtures.A": set()}, {"Fixtures.A"}, set())
        with self.assertRaisesRegex(ValueError, "no build target"):
            direct["plan"]({"Stray": set()}, {"Stray"}, set())
        with self.assertRaisesRegex(ValueError, "still imports deleted"):
            direct["plan"]({"Runs": {"RunChecks.A"}}, set(), {"RunChecks.A"})
        with self.assertRaisesRegex(ValueError, "deleted build target"):
            direct["plan"]({}, set(), {"Coverage"})

    def test_lean_paths_are_unique_and_canonical(self):
        for paths in (["Whitefoot.Value.lean"], ["A.lean", "A.lean"]):
            with self.assertRaises(ValueError):
                direct["imports"](paths)

    def test_all_bad_headers_have_a_path(self):
        imports = direct["imports"]
        rows = [{"errors": ["unexpected token"]}, {"errors": ["missing identifier"]}]
        with patch.dict(imports.__globals__, command=lambda *a, **kw: json.dumps({"imports": rows})):
            with self.assertRaises(ValueError) as failure:
                imports(["A.lean", "B.lean"])
        self.assertIn("A.lean: unexpected token", str(failure.exception))
        self.assertIn("B.lean: missing identifier", str(failure.exception))

    def test_standard_interface_readers(self):
        root = SCRIPT.resolve().parents[1]
        rows = [s.split() for s in (root / "proof/fixture-inputs").read_text().splitlines()]
        for name in ("time", "io", "text", "fs", "net", "process"):
            readers = direct["input_readers"](rows, {f"lib/std/{name}/module.wfm"})
            self.assertIn("Fixtures/StandardInterfaces.lean", readers)
            if name == "time":
                self.assertIn("Fixtures/ProgramFiles.lean", readers)
                self.assertIn("Fixtures/ProgramHosts.lean", readers)

    def test_elaboration_inputs_include_literal_reads(self):
        root = SCRIPT.resolve().parents[1]
        table = (root / "proof/fixture-inputs").read_text().splitlines()
        readers = {path: names for path, *names in map(str.split, table)}
        for path in readers:
            if not path.startswith("?"):
                self.assertTrue((root / path).is_file(), path)
        for source in (root / "proof/Fixtures").rglob("*.lean"):
            text = source.read_text()
            paths = [(source.parent / p) for p in re.findall(r'include_(?:str|bytes)\s+"([^"]+)"', text)]
            if "IO.FS.read" in text:
                paths.extend(root / "proof" / p for p in re.findall(r'"(\.\./tests/[^"]+\.wf)"', text))
            for path in paths:
                self.assertIn(source.stem, readers[str(path.resolve().relative_to(root))])

    def test_limits_keep_other_results_and_both_ends_of_large_errors(self):
        root = direct["document"](0, REQUEST)
        suite = ET.SubElement(root, "testsuite", name="checks")
        ET.SubElement(suite, "testcase", name="static")
        case = ET.SubElement(suite, "testcase", name="proof")
        ET.SubElement(case, "failure").text = "before" + "<" * 40000 + "after"
        bounded = direct["bounded"]
        with patch.dict(bounded.__globals__, OUTPUT_LIMIT=65536):
            xml = bounded(root)
        self.assertLess(len(xml.encode()), 65536)
        self.assertEqual(len(ET.fromstring(xml).findall(".//testcase")), 2)
        for part in ("before", "truncated", "after"):
            self.assertIn(part, xml)

    def test_large_diagnostic_between_progress_lines_survives_both_limits(self):
        stage = direct["stage"]
        code = """print('a'*50000)
print('error: File.lean:2:3: first', '<'*100000, 'last')
print('b'*50000)"""
        with patch.dict(stage.__globals__, OUTPUT_LIMIT=65536):
            root = direct["document"]()
            direct["error"](root, "proof", stage([sys.executable, "-c", code]))
            xml = direct["bounded"](root)
        self.assertLess(len(xml.encode()), 65536)
        for part in ("error: File.lean:2:3: first", "truncated", "last"):
            self.assertIn(part, ET.fromstring(xml).findtext(".//error"))

    def test_builder_faults_need_signals_or_kernel_events_not_diagnostics(self):
        for run in (direct["stage"], direct["command"]):
            with self.assertRaisesRegex(RuntimeError, "out of memory") as raised:
                run([sys.executable, "-c", "print('out of memory: Cannot fork'); exit(1)"])
            self.assertNotIsInstance(raised.exception, direct["BuilderFault"])
            with self.assertRaisesRegex(direct["BuilderFault"], "signal"):
                run([sys.executable, "-c", "import os; os.kill(os.getpid(), 15)"])
        with patch.object(Path, "read_text", side_effect=["oom_kill 0", "max 0", "oom_kill 1",
                                                         "oom_kill 0", "max 1"]):
            self.assertIsNone(direct["resource_fault"]())
            self.assertIn("killed", direct["resource_fault"]())
            self.assertIn("process limit", direct["resource_fault"]())

    def test_timeout_keeps_the_failure_and_reason(self):
        run = direct["run"]
        for name in ("proof", "proof.yml"):
            root = direct["document"]()
            direct["error"](root, "direct", "timed out building B.lean")
            suite = ET.SubElement(root, "testsuite", name="checks")
            case = ET.SubElement(suite, "testcase", name=name)
            ET.SubElement(case, "failure").text = "error: A.lean:1:2: out of memory"
            with tempfile.TemporaryDirectory() as tmp, patch.dict(run.__globals__, build=Mock(return_value=root)):
                status, xml = run(dict(REQUEST, checks=[name]), None, Path(tmp), whole=name == "proof.yml")
            self.assertEqual(status, 124)
            self.assertIn("A.lean", ET.fromstring(xml).findtext(".//failure"))
            self.assertIn("timed out building B.lean", xml)

    def test_added_deleted_and_changed_submodules_need_hosted_checks(self):
        changed = direct["changed_submodule"]
        for modes in ("000000 160000", "160000 000000", "160000 160000", "100644 100644"):
            diff = Mock(return_value=f":{modes} dbadbb77 3a1dcb00 M\tdesign/skill")
            with patch.dict(changed.__globals__, git=diff):
                self.assertEqual(changed("seed"), "design/skill" if "160000" in modes else None)
                self.assertEqual(diff.call_args.args[-2:], ("seed", "HEAD"))

    def test_whole_builder_failure_leaves_the_workflow_unjudged(self):
        run = direct["run"]
        build = Mock(side_effect=OSError("Cannot fork"))
        with tempfile.TemporaryDirectory() as tmp, patch.dict(run.__globals__, build=build):
            work = Path(tmp)
            request = dict(REQUEST, checks=["proof.yml"])
            status, xml = run(request, None, work, whole=True)
            self.assertEqual(status, 124)
            root = ET.fromstring(xml)
            self.assertIsNone(root.find(".//error"))
            self.assertIsNone(root.find(".//failure"))
            self.assertIn("Cannot fork", root.find(".//testcase[@name='proof.yml']/skipped").get("message"))
            self.assertFalse((work / "ready-v2").exists())

    def test_configuration_builds_everything_and_only_a_pass_clears_deferred(self):
        proof = direct["proof"]
        for config in ("lakefile.lean", "lakefile.toml", "lake-manifest.json", "lean-toolchain"):
            full = Mock(side_effect=[RuntimeError("broken"), "all built"])
            git = Mock(side_effect=["proof/" + config, "proof/A.lean"] * 2)
            state = dict(pending=["A"])
            with patch.dict(proof.__globals__, git=git, full_proof=full):
                q = dict(since=REQUEST["base"], reach=False)
                with self.assertRaisesRegex(RuntimeError, "broken"):
                    proof(q, state)
                self.assertEqual(state["pending"], ["A"])
                self.assertIn("all built", proof(q, state))
                self.assertEqual(state["pending"], [])

    def test_no_change_prunes_even_after_a_stopped_build(self):
        proof = direct["proof"]
        prune = Mock()
        state = dict(pending=["A"])
        with patch.dict(proof.__globals__, git=Mock(return_value=""), command=prune):
            proof(dict(since=REQUEST["base"], reach=False), state)
        prune.assert_called_once_with(["perl", direct["HELPERS"] / "proof-cache.pl"], cwd="proof")
        self.assertEqual(state["pending"], ["A"])

    def test_capture_bounds_both_streams_and_names_the_file_on_timeout(self):
        capture = direct["capture"]
        with patch.dict(capture.__globals__, OUTPUT_LIMIT=128):
            for fd in (1, 2):
                with subprocess.Popen([sys.executable, "-c", f"import os; os.write({fd}, b'x'*256)"],
                                      stdout=subprocess.PIPE, stderr=subprocess.PIPE) as proc:
                    with self.assertRaisesRegex(RuntimeError, "output exceeded"):
                        capture(proc, time.monotonic() + 5)
            with subprocess.Popen([sys.executable, "-c", "import os,time;os.write(2,b'A.lean');time.sleep(5)"],
                                  stdout=subprocess.PIPE, stderr=subprocess.PIPE) as proc:
                try:
                    with self.assertRaisesRegex(RuntimeError, "A.lean"):
                        capture(proc, time.monotonic() + 1)
                finally:
                    proc.kill()

    def test_last_passing_proof_and_replay(self):
        run = direct["run"]
        build = Mock()
        with tempfile.TemporaryDirectory() as tmp, patch.dict(run.__globals__, build=build):
            work = Path(tmp)
            def response(body):
                build.return_value = ET.fromstring(
                    '<testsuites><pending>["A","B"]</pending><testsuite name="checks">'
                    '<testcase name="proof">' + body + '</testcase></testsuite></testsuites>')
            response("<failure>bad</failure>")
            first = run(REQUEST, None, work)
            self.assertEqual(first[0], 1)
            self.assertFalse((work / "proof").exists())
            self.assertEqual(first, run(REQUEST, None, work))
            build.assert_called_once()
            response("<skipped/>")
            run(dict(REQUEST, call="a"*32), None, work)
            self.assertFalse((work / "proof").exists())
            response("")
            with patch.dict(run.__globals__, atomic=Mock(side_effect=OSError("disk full"))):
                with self.assertRaises(OSError):
                    run(dict(REQUEST, call="c"*32), None, work)
            self.assertFalse((work / "proof").exists())
            status, xml = run(dict(REQUEST, call="c"*32), None, work)
            self.assertEqual(status, 0)
            self.assertEqual({p.get("name"): p.get("value") for p in ET.fromstring(xml).find("properties")},
                             {"wf.deferred":"2", "wf.call":"c"*32, "wf.commit":REQUEST["commit"]})
            run(dict(REQUEST, call="d"*32, commit="f"*40), None, work)
            self.assertEqual(build.call_args.args[0]["since"], REQUEST["commit"])
            self.assertEqual(build.call_args.args[0]["pending"], ["A","B"])

    def main_build(self, main, revision):
        for path in direct["PINS"]:
            (main / path).parent.mkdir(parents=True, exist_ok=True)
            (main / path).write_text("pinned")
        (main / ".wf-revision").write_text(revision)
        return main

    def test_a_work_that_took_in_main_starts_from_mains_build(self):
        build = direct["build"]
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            repo, work = root / "repo", root / "works/i/1"
            work.mkdir(parents=True)
            git = lambda *a: subprocess.check_output(["git", "--git-dir", repo, *a], text=True).strip()
            subprocess.check_call(["git", "init", "-q", "--bare", repo])
            tree = subprocess.check_output(["git", "--git-dir", repo, "mktree"], input="", text=True).strip()
            commit = lambda name, *parents: git("-c", "user.name=t", "-c", "user.email=t@t", "commit-tree", tree,
                                                "-m", name, *(x for p in parents for x in ("-p", p)))
            old = commit("old")
            new = commit("new", old)
            own = commit("own", old)
            joined = commit("joined", own, new)
            seen = []

            def copy(args, **kwargs):
                if args[0] == "cp":
                    target = Path(args[-1])
                    target.mkdir()
                    seen.append((root / "main/.wf-revision").read_text())
                    return Mock(returncode=0)
                return real(args, **kwargs)

            real = subprocess.run
            q = lambda commit, **kw: dict(REQUEST, commit=commit, base=old, since=old, pending=["A"], reach=False,
                                          whole=False, deadline=time.monotonic() + 9, **kw)
            stop = Mock(side_effect=RuntimeError("stop"))
            with patch.dict(build.__globals__, ROOT=root, MAIN=self.main_build(root / "main", old), sandbox=stop), \
                    patch("subprocess.run", copy), patch("shutil.disk_usage", return_value=Mock(free=10**12)):
                def ask(request):
                    with self.assertRaisesRegex(RuntimeError, "stop"):
                        build(request, repo, work)
                    return request

                self.assertFalse(ask(q(own))["behind"])
                self.main_build(root / "main", new)
                self.assertTrue(ask(q(own))["behind"])
                self.assertEqual(seen, [old])  # its own build is still the nearer one
                request = q(joined)
                request.update(base=new, since=own)
                ask(request)
                self.assertEqual(seen, [old, new])
                self.assertEqual((request["since"], request["pending"]), (new, []))
                ask(q(joined))
                self.assertEqual(seen, [old, new])
                self.assertFalse(ask(dict(q("d" * 40)))["behind"])

    def test_a_branch_from_before_the_build_changed_is_told_to_take_in_main(self):
        outdated = direct["outdated"]
        lakefile = "proof/lakefile.lean\0"
        q = dict(REQUEST, behind=True, seed="f" * 40)
        with tempfile.TemporaryDirectory() as tmp:
            main = Path(tmp)
            for since, own, checks, told in ((lakefile, "", ["proof"], True), (lakefile, lakefile, ["proof"], False),
                                             ("", "", ["proof"], False), (lakefile, "", ["runtime"], False)):
                changes = {q["seed"]: since, q["base"]: own}
                with patch.dict(outdated.__globals__, git=lambda *a: changes[a[4]]):
                    answer = outdated(q, checks, main)
                    self.assertEqual("main changed proof/lakefile.lean after" in (answer or ""), told)
                    self.assertIsNone(outdated(dict(q, behind=False), checks, main))
            (main / ".github").mkdir()
            (main / ".github/direct-static.sh").write_text("")
            before = os.getcwd()
            os.chdir(tmp)
            try:
                self.assertIsNone(outdated(q, ["static"], main))
                (main / "work").mkdir()
                os.chdir("work")
                self.assertIn("direct-static.sh", outdated(q, ["static"], main))
            finally:
                os.chdir(before)

    def small_proof(self, files, kept, **replace):
        """Runs `proof` over sources of the given text, of which `kept` were built as they stand in it."""
        proof = direct["proof"]
        graph = {"Whitefoot": {"Whitefoot.A", "Whitefoot.B", "Whitefoot.C"}, "Whitefoot.A": {"Init"},
                 "Whitefoot.B": {"Whitefoot.A"}, "Whitefoot.C": {"Whitefoot.B"}}
        path = lambda name: name.replace(".", "/") + ".lean"
        sha = lambda text: direct["hashlib"].sha1(text.encode()).hexdigest()
        state, before = dict(pending=[]), os.getcwd()
        with tempfile.TemporaryDirectory() as tmp:
            os.chdir(tmp)
            try:
                for name in graph:
                    Path("proof", path(name)).parent.mkdir(parents=True, exist_ok=True)
                    Path("proof", path(name)).write_text(files.get(name, name))
                Path("proof/.lake").mkdir()
                record = Path("proof/.lake/whitefoot-sources")
                record.write_text("".join(f"{sha(text)} {path(name)}\n" for name, text in kept.items()))
                changed = "\0".join("proof/" + path(name) for name in files)
                every = "\0".join("proof/" + path(name) for name in graph)
                try:
                    with patch.dict(proof.__globals__, git=Mock(side_effect=[changed, every]), command=Mock(),
                                    axioms=Mock(), imports=Mock(return_value=graph), **replace):
                        proof(dict(since=REQUEST["base"], reach=False, pending=[]), state)
                finally:
                    built = {line.split(" ")[1]: line.split(" ")[0] for line in record.read_text().splitlines()}
                    self.left = {name for name in graph
                                 if built.get(path(name)) != sha(files.get(name, name))}
            finally:
                os.chdir(before)
        return state

    def warmed(self, during=lambda work: None):
        """Prepares one work's build and says what `warm_one` said and what its tree then holds."""
        warm_one = direct["warm_one"]
        with tempfile.TemporaryDirectory() as tmp:
            root, repo = Path(tmp) / "root", Path(tmp) / "repo"
            work = root / "works/i/7"
            for path in (root / "main", repo, work / "tree", work / "git"):
                path.mkdir(parents=True)
            # A batch landed after this work's tree was begun.
            (root / "main/.wf-revision").write_text("m2\n")
            (work / "seed").write_text("m1")
            (work / "tree/old").touch()

            def build(q, args, fd):
                self.assertEqual(q["seed"], "m2")
                (root / "warming/tree/built").touch()
                during(work)
                return ET.fromstring("<testsuites/>")

            real = subprocess.run
            copy = lambda args, **kwargs: real([a for a in args if not str(a).startswith("--reflink")], **kwargs)
            with patch.dict(warm_one.__globals__, ROOT=root, MAIN=root / "main", sandbox=Mock(), sandboxed=build,
                            contains=Mock(return_value=False),
                            location=Mock(return_value=(repo, work, ""))), patch("subprocess.run", copy):
                said = warm_one(dict(REQUEST, work=7, warm=True))
            return said, sorted(p.name for p in (work / "tree").glob("*")), (root / "warming").exists()

    def test_a_build_prepared_takes_the_place_of_the_works_tree(self):
        self.assertEqual(self.warmed(), ("built", ["built", "old"], False))

    def test_a_build_prepared_for_a_work_that_began_anew_is_not_used(self):
        said, held, _ = self.warmed(lambda work: (work / "seed").write_text("m3"))
        self.assertIn("begun anew", said)
        self.assertEqual(held, ["old"])

    def test_the_lists_of_modules_are_read_and_left_to_the_whole_build(self):
        stage = Mock(return_value="\u2714 [1/2] Built Whitefoot.B (3s)\n")
        every = {name: name for name in ("Whitefoot", "Whitefoot.A", "Whitefoot.B", "Whitefoot.C")}
        state = self.small_proof({"Whitefoot": "new", "Whitefoot.B": "new"}, every, stage=stage)
        self.assertEqual(stage.call_args.args[0][-1:], ["+Whitefoot.B"])
        self.assertEqual(state["pending"], ["Whitefoot", "Whitefoot.C"])
        # C is out of date though its own text is not new, so it must not be recorded as built.
        self.assertEqual(self.left, {"Whitefoot", "Whitefoot.C"})
        with self.assertRaisesRegex(ValueError, "imports Whitefoot.C, which has no file"):
            direct["plan"]({"Whitefoot": {"Whitefoot.C"}}, set(), set())

    def test_a_build_too_wide_is_handed_over_before_it_starts(self):
        every = {name: name for name in ("Whitefoot", "Whitefoot.A", "Whitefoot.B", "Whitefoot.C")}
        stage = Mock(return_value="")
        # A changed and C with it, so B between them is built too: three modules without a known time.
        busy, idle = patch("os.getloadavg", return_value=(99, 0, 0)), patch("os.getloadavg", return_value=(0, 0, 0))
        with busy, patch("os.cpu_count", return_value=32), \
                self.assertRaisesRegex(direct["TooWide"], "3 modules would be built, some 30 module seconds, 30 of them one"):
            self.small_proof({"Whitefoot.A": "new", "Whitefoot.C": "new"}, every, stage=stage, WORK_LIMIT=29)
        stage.assert_not_called()
        with idle:
            self.small_proof({"Whitefoot.A": "new", "Whitefoot.C": "new"}, every, stage=stage, WORK_LIMIT=29)
        stage.assert_called_once()
        stage.reset_mock()
        self.small_proof({"Whitefoot.A": "new"}, every, stage=stage, WORK_LIMIT=29)
        stage.assert_called_once()

    def test_a_failed_build_records_what_it_finished(self):
        stage = Mock(side_effect=RuntimeError("lake exited 1\n\u2714 [1/3] Built Whitefoot.A (3s)\nerror: Whitefoot/B.lean:1:1: no"))
        every = {name: name for name in ("Whitefoot", "Whitefoot.A", "Whitefoot.B", "Whitefoot.C")}
        with self.assertRaises(RuntimeError):
            self.small_proof({"Whitefoot.A": "new", "Whitefoot.B": "new"}, every, stage=stage)
        self.assertEqual(self.left, {"Whitefoot", "Whitefoot.B", "Whitefoot.C"})

    def test_a_request_handed_over_has_its_own_status_and_is_replayed(self):
        run = direct["run"]
        build = Mock(return_value=ET.fromstring(
            '<testsuites hand-over="too wide" advance="1"><pending>["Whitefoot.A"]</pending></testsuites>'))
        with tempfile.TemporaryDirectory() as tmp, patch.dict(run.__globals__, build=build):
            ask = Mock()
            with patch.dict(run.__globals__, ask_warm=ask):
                first = run(dict(REQUEST, checks=["static", "proof"]), None, Path(tmp))
            ask.assert_called_once()
            self.assertEqual(first[0], 75)
            self.assertEqual(first, run(REQUEST, None, Path(tmp)))
            build.assert_called_once()
            # The next request builds what changed from here on, and still owes what this one did not build.
            self.assertEqual(json.loads((Path(tmp) / "proof").read_text()),
                             {"since": REQUEST["commit"], "pending": ["Whitefoot.A"]})

    def test_a_machine_kept_for_batches_hands_every_other_work_over(self):
        main = direct["main"]
        with tempfile.TemporaryDirectory() as tmp:
            root, ran = Path(tmp), Mock(return_value=(0, "ran"))
            def ask(kind, **changed):
                line = json.dumps(dict(REQUEST, **changed)).encode() + b"\n"
                with patch.dict(main.__globals__, ROOT=root, run=ran), patch("builtins.print"), \
                        patch.object(sys, "argv", ["direct-check", kind]), \
                        patch.object(sys, "stdin", Mock(buffer=Mock(readline=Mock(return_value=line)))):
                    return main({})
            self.assertEqual(ask("run"), 0)
            (root / "batches-only").touch()
            self.assertEqual([ask("run"), ask("reach")], [75, 75])
            self.assertEqual(ran.call_count, 1)
            self.assertEqual(ask("whole", checks=["proof.yml"]), 0)
            with patch.dict(main.__globals__, ROOT=root):
                direct["batch_dir"](REQUEST).mkdir(parents=True)
            self.assertEqual(ask("run"), 0)
            self.assertEqual(ask("run", work=2), 75)

    def test_space_check_refuses_a_new_tree(self):
        run = direct["run"]
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            main = self.main_build(root / "main", "f" * 40)
            with patch.dict(run.__globals__, ROOT=root, MAIN=main), \
                    patch("shutil.disk_usage", return_value=Mock(free=49_999_999_999)):
                work = root / "works/i/2"
                status, xml = run(REQUEST, root, work)
                self.assertEqual(status, 124)
                self.assertIn("50 GB", ET.fromstring(xml).findtext(".//error"))
                self.assertFalse((work / "copy").exists())

    def test_cleanup_respects_the_supervisors_byte_lock(self):
        collect = direct["collect"]
        with tempfile.TemporaryDirectory() as tmp, patch.dict(collect.__globals__, ROOT=Path(tmp)):
            root = Path(tmp)
            busy, stale, fresh = [root / "works/i" / str(n) for n in (2, 3, 4)]
            for work in (busy, stale, fresh):
                (work / "copy").mkdir(parents=True)
            for work in (busy, stale):
                os.utime(work, (0, 0))
            with (root / "wf-lock").open("a") as lock, subprocess.Popen(
                    [sys.executable, "-c", "import fcntl; fcntl.lockf(1,fcntl.LOCK_EX,1,2); "
                     "print('locked', file=__import__('sys').stderr,flush=True); input()"],
                    stdout=lock, stderr=subprocess.PIPE, stdin=subprocess.PIPE) as holder:
                self.assertEqual(holder.stderr.readline().strip(), b"locked")
                with patch.dict(collect.__globals__, remove=Mock()) as env:
                    collect(root, fresh.parent / "1")
                    env["remove"].assert_called_once_with(root, stale, "refs/wf/i/3/")
                holder.communicate(b"done\n")
            self.assertTrue((busy / "copy").exists())
            self.assertFalse((fresh / "copy").exists())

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
    def test_whole_is_separate_and_only_the_last_completed_call_can_land(self):
        run = direct["run"]
        request = dict(REQUEST, checks=["proof.yml"])
        def build(q, repo, work):
            self.assertTrue(q["whole"])
            self.assertLessEqual(q["deadline"], direct["START"] + request["seconds"] - 5)
            (work / "tree").mkdir(exist_ok=True)
            return ET.fromstring('<testsuites><testsuite name="checks">'
                                 '<testcase name="proof.yml"/></testsuite></testsuites>')
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            main = root / "main"
            main.mkdir()
            with patch.dict(run.__globals__, ROOT=root, MAIN=main, build=build):
                work = direct["batch_dir"](request)
                self.assertNotEqual(work, direct["location"](request)[1])
                passed = run(request, None, work, whole=True)
                self.assertEqual(passed[0], 0)
                (work / "ready-v2").rename(work / "ready")
                with self.assertRaises(ValueError):
                    direct["landed"](request)
                second = dict(request, call="c"*32, commit="f"*40)
                run(second, None, work, whole=True)
                self.assertEqual(run(request, None, work, whole=True), passed)
                for wrong in (request, dict(second, commit=request["commit"])):
                    with self.assertRaises(ValueError):
                        direct["landed"](wrong)
                fd = os.open(main, os.O_DIRECTORY)
                try:
                    fcntl.flock(fd, fcntl.LOCK_SH)
                    direct["landed"](second)
                    self.assertTrue((root / "retired" / str(os.fstat(fd).st_ino)).is_dir())
                finally:
                    os.close(fd)
                direct["reap"]()
                self.assertFalse(list((root / "retired").iterdir()))
                direct["landed"](second)
                self.assertEqual((main / ".wf-revision").read_text(), second["commit"])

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
