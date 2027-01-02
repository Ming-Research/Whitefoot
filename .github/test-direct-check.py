"""Tests of the installed command. No toolchain, user scope or network needed."""

import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile
import time
from types import SimpleNamespace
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

    def test_lean_peak_identifies_the_module(self):
        with tempfile.TemporaryDirectory() as tmp:
            proc = Path(tmp)
            task = proc / "31"
            task.mkdir()
            (task / "cmdline").write_bytes(b"lean\0/w/proof/Whitefoot/A.lean\0--json\0")
            # The mapped build files are not the process's own memory.
            for name, peak, mapped, over in (("lake", 16, 3, False), ("lean", 15, 3, False), ("lean", 16, 3, True)):
                (task / "status").write_text(
                    f"Name:\t{name}\nVmHWM:\t{peak * 1024**2} kB\nRssFile:\t{mapped * 1024**2} kB\n")
                state = {}
                message = direct["lean_over_limit"](12, state, proc)
                if over:
                    self.assertEqual(message[0], 31)
                    self.assertIn("Whitefoot/A.lean", message[1])
                    self.assertIn("12 GiB", message[1])
                else:
                    self.assertIsNone(message)
                    if name == "lean":
                        self.assertIn("Whitefoot/A.lean", state["last_lean"])
            (task / "cmdline").write_bytes(b"lean\0--stdin\0")
            self.assertIn("Whitefoot/A.lean", direct["lean_over_limit"](
                10, {"building": "Whitefoot/A.lean"}, proc)[1])

    @unittest.skipUnless(sys.platform == "linux", "Linux user scopes")
    def test_scope_bounds(self):
        sandbox = direct["sandbox"]
        tree = SCRIPT.resolve().parents[1]
        with patch.dict(sandbox.__globals__, {"MAIN": tree}):
            args = sandbox(tree, tree, 3, [Path(name) for name in ("r", "l", "c", "s")])
            self.assertIn("MemoryMax=80G", args)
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
            self.assertIn("Whitefoot/ReadProgram/StandardInterfaces.lean", readers)
            if name == "time":
                self.assertIn("Fixtures/ProgramFilesDefs.lean", readers)
                self.assertIn("Fixtures/ProgramHostsDefs.lean", readers)

    def test_elaboration_inputs_include_literal_reads(self):
        root = SCRIPT.resolve().parents[1]
        table = (root / "proof/fixture-inputs").read_text().splitlines()
        readers = {path: names for path, *names in map(str.split, table)}
        for path in readers:
            if not path.startswith("?"):
                self.assertTrue((root / path).is_file(), path)
        for source in (*(root / "proof/Fixtures").rglob("*.lean"), *(root / "proof/Whitefoot").rglob("*.lean")):
            text = source.read_text()
            paths = [(source.parent / p) for p in re.findall(r'include_(?:str|bytes)\s+"([^"]+)"', text)]
            if "IO.FS.read" in text:
                paths.extend(root / "proof" / p for p in re.findall(r'"(\.\./tests/[^"]+\.wf)"', text))
            name = source.relative_to(root / "proof").with_suffix("")
            reader = name.name if name.parts[0] == "Fixtures" else name.as_posix()
            for path in paths:
                self.assertIn(reader, readers[str(path.resolve().relative_to(root))])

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
                q = dict(since=REQUEST["base"])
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
            proof(dict(since=REQUEST["base"]), state)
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

    def test_a_batchs_tree_is_kept_until_it_lands_or_the_toolchain_changes(self):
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
            q = lambda commit, **kw: dict(REQUEST, commit=commit, base=old, since=old, pending=["A"],
                                          whole=False, deadline=time.monotonic() + 9, **kw)
            stop = Mock(side_effect=RuntimeError("stop"))
            with patch.dict(build.__globals__, ROOT=root, MAIN=self.main_build(root / "main", old), sandbox=stop,
                            prepare=Mock()), \
                    patch("subprocess.run", copy), patch("shutil.disk_usage", return_value=Mock(free=10**12)):
                def ask(request):
                    with self.assertRaisesRegex(RuntimeError, "stop"):
                        build(request, repo, work)
                    return request

                ask(q(own))
                self.main_build(root / "main", new)
                request = q(joined)
                request.update(base=new, since=own)
                ask(request)
                self.assertEqual(seen, [old])  # what the batch built is kept
                # What main changed since the last passing proof is main's.
                self.assertEqual((request["since"], request["pending"]), (new, []))
                (work / "tree").rmdir()  # as landing leaves it
                ask(q(joined))
                self.assertEqual(seen, [old, new])
                (root / "main" / direct["PINS"][0]).write_text("another")
                ask(q(joined))
                self.assertEqual(seen, [old, new, new])

    PINNED = {"rust-toolchain.toml": '[toolchain]\nchannel = "1.99.1"\ncomponents = ["clippy"]\n',
              "proof/lean-toolchain": "leanprover/lean4:v4.35.0\n",
              "compiler/Cargo.toml": '[package]\nname = "w"\nversion = "0.1.0"\nedition = "2024"\n'
                                     'build = "build.rs"\n[dependencies]\nsha2 = "0.11"\n',
              "compiler/Cargo.lock": 'version = 4\n[[package]]\nname = "w"\nversion = "0.1.0"\n[[package]]\n'
                                     'name = "sha2"\nversion = "0.11.0"\n'
                                     'source = "registry+https://github.com/rust-lang/crates.io-index"\n',
              ".gitmodules": '[submodule "design/skill"]\n\tpath = design/skill\n\turl = https://github.com/o/skill.git\n'}

    def prepared(self, fail=None, links=("design/skill",), look=None, **changed):
        """Prepares a commit with some pins changed from main's. Returns what was started outside the sandbox."""
        prepare, started = direct["prepare"], []
        texts = dict(self.PINNED, **{path: text for path, text in changed.items()})
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for path, text in self.PINNED.items():
                (root / "main" / path).parent.mkdir(parents=True, exist_ok=True)
                (root / "main" / path).write_text(text)
            repo = root / "repo"
            git = lambda *args, **kw: subprocess.run(["git", "-C", repo, *args], check=True, text=True,
                                                     stdout=subprocess.PIPE, **kw).stdout.strip()
            subprocess.check_call(["git", "init", "-q", repo])
            for path, text in texts.items():
                sha = git("hash-object", "-w", "--stdin", input=text)
                git("update-index", "--add", "--cacheinfo", f"100644,{sha},{path}")
            for path in links:
                git("update-index", "--add", "--cacheinfo", f"160000,{'d' * 40},{path}")
            commit = git("-c", "user.name=t", "-c", "user.email=t@t", "commit-tree", git("write-tree"), "-m", "c")
            for path in ("rust/toolchains/1.99.1-x86_64-unknown-linux-gnu", "cargo/registry", "skills/" + "d" * 40,
                         "elan/toolchains/leanprover--lean4---v4.35.0"):
                (root / path).mkdir(parents=True)
            real = direct["command"]
            seen = look(root) if look else lambda: None

            def command(args, cwd=None, env=None, **kwargs):
                if env is None:
                    return real(args, **kwargs)
                self.assertNotIn("RUSTUP_TOOLCHAIN", env)
                seen()
                manifest = Path(cwd, "Cargo.toml")
                started.append([args[0].rsplit("/", 1)[-1], *args[1:], manifest.read_text() if manifest.exists() else ""])
                if fail:
                    raise RuntimeError(fail)
                if args[0] == "git" and args[1] == "init":
                    (Path(args[-1]) / ".git").mkdir(parents=True)
                return ""
            homes = {"RUSTUP_HOME": "rust", "ELAN_HOME": "elan", "CARGO_HOME": "cargo"}
            with patch.dict(prepare.__globals__, ROOT=root, MAIN=root / "main", command=command), \
                    patch.dict(os.environ, {name: str(root / path) for name, path in homes.items()},
                               RUSTUP_TOOLCHAIN="other"):
                q = dict(REQUEST, commit=commit, deadline=time.monotonic() + 9)
                paths = prepare(q, repo / ".git")
                self.assertEqual(paths[3].parent, root / "skills")
        return started

    def test_mains_own_pins_are_not_fetched_again(self):
        self.assertEqual(self.prepared(), [])

    def test_each_changed_pin_is_fetched_by_its_checked_name_alone(self):
        change = {"rust-toolchain.toml": '[toolchain]\nchannel = "nightly-2026-12-20"\ncomponents = ["rustfmt"]\n'}
        rust, crates = self.prepared(**change)
        self.assertEqual(rust[:4], ["rustup", "toolchain", "install", "nightly-2026-12-20"])
        self.assertEqual(rust[-3:-1], ["--component", "rustfmt"])
        self.assertEqual(crates[:3], ["cargo", "fetch", "--locked"])
        lean, = self.prepared(**{"proof/lean-toolchain": "leanprover/lean4:v4.36.0-rc1\n"})
        self.assertEqual(lean[:-1], ["elan", "toolchain", "install", "leanprover/lean4:v4.36.0-rc1"])
        crates, = self.prepared(**{"compiler/Cargo.toml": self.PINNED["compiler/Cargo.toml"] + 'cfg-if = "1"\n'})
        # Only names of packages reach Cargo: nothing that it could run or fetch elsewhere.
        self.assertIn('"cfg-if" = {"version" = "1"}', crates[-1])
        self.assertNotIn("build.rs", crates[-1])

    def test_what_a_fetch_cut_off_left_is_not_taken_for_whole(self):
        text = "leanprover/lean4:v4.36.0"
        name = hashlib.sha256(text.encode()).hexdigest()
        left = "elan/toolchains/leanprover--lean4---v4.36.0"
        with tempfile.TemporaryDirectory() as other:
            kept = Path(other) / "kept"
            for begun in (True, False):
                def look(root):
                    (root / left).mkdir()
                    if begun:
                        (root / "fetched").mkdir()
                        (root / "fetched" / (name + ".begun")).touch()
                    return lambda: kept.write_text(str((root / left).exists()))
                self.prepared(look=look, **{"proof/lean-toolchain": text})
                self.assertEqual(kept.read_text(), str(not begun))

    def test_a_changed_submodule_is_fetched_at_its_commit(self):
        with patch.object(Path, "is_dir", lambda path: path.parent.name != "skills" and os.path.isdir(path)), \
                patch.object(Path, "rename"):
            _, fetch, checkout = self.prepared()
        self.assertEqual(fetch[-3:-1], ["https://github.com/o/skill.git", "d" * 40])
        self.assertEqual(checkout[-2], "d" * 40)

    def test_a_pin_that_is_no_plain_name_is_refused_as_the_changes_fault(self):
        sha2 = 'sha2 = "0.11"'
        cargo, lock = self.PINNED["compiler/Cargo.toml"], self.PINNED["compiler/Cargo.lock"]
        for path, text in (("rust-toolchain.toml", '[toolchain]\npath = "/w/tools"\n'),
                           ("rust-toolchain.toml", '[toolchain]\nchannel = "stable"\n'),
                           ("rust-toolchain.toml", '[toolchain]\nchannel = "1.99.1"\ncomponents = ["--force"]\n'),
                           ("proof/lean-toolchain", "someone/lean4:v4.35.0"),
                           ("proof/lean-toolchain", "leanprover/lean4:stable"),
                           ("compiler/Cargo.toml", cargo.replace(sha2, 'sha2 = {git = "https://example.org/x"}')),
                           ("compiler/Cargo.toml", cargo.replace(sha2, 'sha2 = {path = "/etc"}')),
                           ("compiler/Cargo.lock", lock.replace("registry+", "git+"))):
            with self.subTest(text=text), self.assertRaises(direct["PinRefused"]):
                self.prepared(**{path: text})
        for links in ((), ("design/skill", "other")):
            with self.subTest(links=links), self.assertRaises(direct["PinRefused"]):
                self.prepared(links=links)
        with patch.object(Path, "is_dir", lambda path: path.parent.name != "skills" and os.path.isdir(path)), \
                self.assertRaisesRegex(direct["PinRefused"], "address"):
            self.prepared(**{".gitmodules": '[submodule "design/skill"]\n\turl = ext::sh -c x\n'})

    def test_a_fetch_that_fails_is_the_machines_fault_and_a_refused_pin_is_not(self):
        lean = {"proof/lean-toolchain": "leanprover/lean4:v4.36.0"}
        with self.assertRaisesRegex(direct["BuilderFault"], "could not fetch Lean .*no route"):
            self.prepared(fail="no route to host", **lean)
        with self.assertRaisesRegex(direct["PinRefused"], "does not match"):
            self.prepared(fail="cannot update the lock file because --locked was passed",
                          **{"compiler/Cargo.lock": self.PINNED["compiler/Cargo.lock"] + "\n"})
        run = direct["run"]
        for fault, status in ((direct["BuilderFault"], 124), (direct["PinRefused"], 1)):
            for whole in (False, True):
                with tempfile.TemporaryDirectory() as tmp, \
                        patch.dict(run.__globals__, build=Mock(side_effect=fault("the reason"))):
                    said = run(dict(REQUEST, checks=["proof.yml"]), None, Path(tmp), whole=whole)
                self.assertEqual(said[0], status)
                self.assertIn("the reason", said[1])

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
                        proof(dict(since=REQUEST["base"], pending=[]), state)
                finally:
                    built = {line.split(" ")[1]: line.split(" ")[0] for line in record.read_text().splitlines()}
                    self.left = {name for name in graph
                                 if built.get(path(name)) != sha(files.get(name, name))}
            finally:
                os.chdir(before)
        return state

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

    def test_a_failed_build_records_what_it_finished(self):
        stage = Mock(side_effect=RuntimeError("lake exited 1\n\u2714 [1/3] Built Whitefoot.A (3s)\nerror: Whitefoot/B.lean:1:1: no"))
        every = {name: name for name in ("Whitefoot", "Whitefoot.A", "Whitefoot.B", "Whitefoot.C")}
        with self.assertRaises(RuntimeError):
            self.small_proof({"Whitefoot.A": "new", "Whitefoot.B": "new"}, every, stage=stage)
        self.assertEqual(self.left, {"Whitefoot", "Whitefoot.B", "Whitefoot.C"})

    def test_space_check_refuses_a_new_tree(self):
        run = direct["run"]
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            main = self.main_build(root / "main", "f" * 40)
            with patch.dict(run.__globals__, ROOT=root, MAIN=main, prepare=Mock()), \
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
    def test_only_the_last_completed_whole_call_can_land(self):
        run = direct["run"]
        request = dict(REQUEST, checks=["proof.yml"])
        def build(q, repo, work):
            self.assertLessEqual(q["deadline"], direct["START"] + request["seconds"] - 5)
            (work / "tree").mkdir(exist_ok=True)
            return ET.fromstring('<testsuites><testsuite name="checks">'
                                 '<testcase name="proof.yml"/></testsuite></testsuites>')
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            main = root / "main"
            main.mkdir()
            with patch.dict(run.__globals__, ROOT=root, MAIN=main, build=build):
                work = direct["location"](request)[1]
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
                # Whatever the mender runs may change the tree that passed.
                run(dict(REQUEST, call="d"*32), None, work)
                with self.assertRaises(ValueError):
                    direct["landed"](second)
                second["call"] = "e"*32
                run(second, None, work, whole=True)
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
    def test_main_exchanges_the_finished_directory(self):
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

    def test_a_batchs_history_gives_the_landings_the_checks_read(self):
        landings, before = direct["landings"], os.getcwd()
        sys.path.insert(0, str(SCRIPT.parent))
        import lot_manifest
        with tempfile.TemporaryDirectory() as tmp:
            os.chdir(tmp)
            try:
                who = ("git", "-c", "user.name=t", "-c", "user.email=t@t")
                run = lambda *args: subprocess.check_output([*who, *args], text=True).strip()
                run("init", "-q")
                tree = run("write-tree")
                commit = lambda *parents, said="c": run("commit-tree", tree, "-m", said,
                                                        *(x for p in parents for x in ("-p", p)))
                base = commit()
                works = [commit(base) for _ in range(2)]
                # A commit id depends on its parents alone here, so the second work begins from the first.
                works[1] = commit(works[0])
                first = commit(base, works[0])
                second = commit(first, works[1])
                mend = commit(second)
                again = commit(mend)
                main = commit(base, said="main moved")
                joined = commit(again, main, said=f"Merge main at {main}\n\nWork: W9")
                last = commit(joined)

                def at(tip):
                    run("update-ref", "HEAD", tip)
                    return landings(base)
                for tip, heads in ((second, works), (mend, [*works, second]), (again, [*works, second, mend]),
                                   (last, [*works, second, mend, main, joined])):
                    manifest = json.loads(at(tip))["manifest"]
                    self.assertEqual([work["head"] for work in manifest["works"]], heads)
                    self.assertEqual((manifest["base"], manifest["tail"]), (base, tip))
                    with patch.dict(os.environ, WHITEFOOT_LOT_MANIFEST=at(tip)):
                        lot_manifest.checked_batch()
                self.assertEqual(landings(main), landings(base))
                at(commit(again, main, said="ordinary merge"))
                self.assertEqual(landings(main), "")
                with patch.dict(os.environ, WHITEFOOT_LOT_MANIFEST=at(commit(mend, works[0]))), \
                        self.assertRaisesRegex(ValueError, "after a repair"):
                    lot_manifest.checked_batch()
                for tip in (base, works[1]):
                    self.assertEqual(at(tip), "")
            finally:
                os.chdir(before)
                sys.path.pop(0)

    def jobs(self, *jobs, **replace):
        """Runs stand-ins for jobs. Returns them by name, the faults and the commands in the order they began."""
        run_jobs, began, faults = direct["run_jobs"], [], []

        def stage(args, env=None):
            began.append(args)
            if args[0] == "fail":
                raise RuntimeError("fail exited 1\nerror: broken")
            return "fine\n"
        jobs = [direct["Job"](check, name, args, build=build) for check, name, args, build in jobs]
        with tempfile.TemporaryDirectory() as tmp:
            live = direct["LIVE"]
            live.logs = {}
            settings = dict(stage=stage, command=Mock(), Path=lambda *parts: Path(tmp, *[str(x).lstrip("/") for x in parts]))
            (Path(tmp) / "tmp").mkdir()
            with patch.dict(run_jobs.__globals__, **dict(settings, **replace)), \
                    patch("os.sched_getaffinity", lambda _: set(range(8)), create=True), \
                    patch("os.sched_setaffinity", create=True):
                run_jobs(jobs, faults, {}, {"deadline": time.monotonic() + 1000})
            del live.logs
        return {job.name: job for job in jobs}, faults, began

    def test_every_job_runs_though_others_fail(self):
        done, faults, _ = self.jobs(("a.yml", "one", ["fail"], None), ("a.yml", "two", ["pass"], None),
                                    ("b.yml", "three", ["pass"], "corpus"))
        self.assertEqual(faults, [])
        self.assertIn("error: broken", done["one"].problem)
        self.assertIsNone(done["two"].problem)
        self.assertIsNone(done["three"].problem)
        self.assertTrue(all(job.seconds is not None for job in done.values()))

    def test_a_program_that_does_not_build_is_told_once_and_fails_what_needs_it(self):
        def programs(jobs, q):
            return {"corpus": "error: src/a.rs:1"}
        done, faults, began = self.jobs(("a.yml", "one", ["one"], "corpus"), ("b.yml", "two", ["two"], "corpus"),
                                        ("b.yml", "three", ["three"], "unit"), ("c.yml", "four", ["four"], None),
                                        test_programs=programs)
        self.assertEqual((faults, sorted(began)), ([], [["four"], ["three"]]))
        self.assertIn("src/a.rs", done["one"].problem)
        self.assertEqual(done["two"].problem, "the corpus test program did not build")

    def test_a_builder_fault_leaves_jobs_unjudged(self):
        broken = Mock(side_effect=direct["BuilderFault"]("make stopped by signal 9"))
        done, faults, _ = self.jobs(("a.yml", "one", ["one"], None), stage=broken)
        self.assertIsNone(done["one"].seconds)
        self.assertIn("signal 9", faults[0])

    def test_a_stage_that_hangs_is_stopped_before_the_request_ends(self):
        for left, limit in ((2400, 1320), (1000, 939), (300, 1320)):
            self.assertAlmostEqual(int(direct["stage_limit"]({"deadline": time.monotonic() + left})), limit, delta=1)

    def judged(self, checks, over=None, **replace):
        """The reply of a sandbox whose checks are stood in for: each case's result and what it says."""
        inside, said = direct["inside"], []

        class Ended(BaseException):
            pass

        def end(status):
            raise Ended

        with tempfile.TemporaryDirectory() as tmp:
            where = lambda *parts: Path(tmp, *[str(x).lstrip("/") for x in parts])
            (Path(tmp) / "tmp").mkdir()
            settings = dict(Path=where, landings=Mock(return_value=""), command=Mock(return_value=""),
                            resource_fault=Mock(return_value=None), lean_over_limit=over or Mock(return_value=None),
                            print=lambda text, **_: said.append(text), HELPERS=SCRIPT.parent)
            os_ = SimpleNamespace(**dict(vars(os), environ={}, _exit=end, setpriority=Mock()))
            with patch.dict(inside.__globals__, **dict(settings, os=os_, **replace)), self.assertRaises(Ended):
                inside(dict(REQUEST, checks=checks, tests=[], pending=[], deadline=time.monotonic() + 60))
        root = ET.fromstring(said[-1])
        return {case.get("name"): (case[0].tag, case[0].text or case[0].get("message"))
                for case in root.iter("testcase")}, root

    def test_only_a_formal_build_earns_the_transfer(self):
        for needed in (False, True):
            full = Mock(return_value="passed")
            cases, root = self.judged(["proof.yml"], needed=Mock(return_value=(needed, "scope")),
                                      full_proof=full, stage=Mock())
            self.assertEqual(cases["proof.yml"][0], "system-out")
            self.assertEqual(full.called, needed)
            self.assertEqual(root.find("formal") is not None, needed)

    def test_a_script_that_cannot_choose_fails_its_check_alone(self):
        def jobs_of(check, q):
            if check == "gate.yml":
                raise RuntimeError("sh exited 2\ngate-matrix.sh: syntax error")
            if check == "sanitizers.yml":
                raise direct["BuilderFault"]("sh stopped by signal 9")
            return [direct["Job"](check, "one", ["true"])], ""

        def run_jobs(jobs, *_):
            for job in jobs:
                job.seconds = 1
        cases, root = self.judged(["gate.yml", "sanitizers.yml", "io-hosts.yml", "proof.yml"], jobs_of=jobs_of,
                                  run_jobs=run_jobs, needed=Mock(side_effect=RuntimeError("change-scope.sh: no table")))
        self.assertEqual({name: tag for name, (tag, _) in cases.items()},
                         {"gate.yml": "failure", "sanitizers.yml": "skipped", "io-hosts.yml": "system-out",
                          "proof.yml": "failure"})
        self.assertIn("syntax error", cases["gate.yml"][1])
        self.assertIn("no table", cases["proof.yml"][1])
        self.assertIn("signal 9", root.findtext("./testsuite[@name='direct']/error"))

    def test_lean_over_its_memory_fails_the_proofs_alone(self):
        lean = subprocess.Popen(["sleep", "60"])
        self.addCleanup(lean.kill)
        told = []

        def over(limit, state):
            if not told:
                told.append(1)
                return lean.pid, "Lean exceeded 12 GiB while building A.lean"

        def full_proof(q):
            raise RuntimeError(f"lake exited {lean.wait()}: error: B.lean:1:1: wrong")

        def run_jobs(jobs, *_):
            lean.wait()
            for job in jobs:
                job.seconds = 1
        cases, root = self.judged(["proof.yml", "gate.yml"], over, full_proof=full_proof, run_jobs=run_jobs,
                                  jobs_of=lambda check, q: ([direct["Job"](check, "one", ["true"])], ""),
                                  needed=Mock(return_value=(True, "")))
        self.assertEqual(cases["gate.yml"][0], "system-out")
        self.assertEqual(cases["proof.yml"][0], "failure")
        self.assertIn("Lean exceeded 12 GiB while building A.lean", cases["proof.yml"][1])
        self.assertIn("B.lean:1:1", cases["proof.yml"][1])
        self.assertIsNone(root.find("./testsuite[@name='direct']"))

    def test_the_parts_of_a_check_come_from_the_scripts_its_workflow_calls(self):
        jobs_of, before = direct["jobs_of"], os.getcwd()
        os.chdir(SCRIPT.resolve().parents[1])
        # The command is not run by make. A make above the tests would have its say in what the inner one prints.
        for name in ("MAKEFLAGS", "MFLAGS", "MAKELEVEL"):
            self.addCleanup(os.environ.update, {name: os.environ[name]} if name in os.environ else {})
            os.environ.pop(name, None)
        try:
            with patch.dict(jobs_of.__globals__, needed=Mock(return_value=(True, "because"))):
                parts, why = jobs_of("sanitizers.yml", REQUEST)
                self.assertEqual(len(parts), 8)
                self.assertEqual((parts[0].args[-1], parts[0].name, why),
                                 ("PART=asan-1/3", "asan conformance 1 of 3", "because"))
                self.assertEqual([job.args[3] for job in jobs_of("io-hosts.yml", REQUEST)[0]],
                                 ["linux-io-native", "linux-io-witnesses"])
            with patch.dict(jobs_of.__globals__, needed=Mock(return_value=(False, "touches nothing"))):
                for check in ("sanitizers.yml", "io-hosts.yml", "map-sanitizers.yml"):
                    self.assertEqual(jobs_of(check, REQUEST), ([], "touches nothing"))
            with self.assertRaises(direct["BuilderFault"]):
                jobs_of("weekly.yml", REQUEST)
            # Every workflow the declaration gives the machine is one the command has.
            import tomllib
            with open("wf-agents.toml", "rb") as declaration:
                whole = tomllib.load(declaration)["ci"]["full"]["whole"]["workflows"]
            with patch.dict(jobs_of.__globals__, needed=Mock(return_value=(True, "")), git=Mock(return_value="e" * 40)):
                real = direct["command"]
                matrix = 'reason=all\nmatrix=[{"name":"unit 1 of 2","group":"unit","shard":"1/2"}]\n'
                with patch.dict(jobs_of.__globals__, command=lambda args, **kw:
                                matrix if args[1] == ".github/gate-matrix.sh" else real(args, **kw)):
                    for check in whole:
                        if check != "proof.yml":
                            self.assertTrue(jobs_of(check, REQUEST)[0], check)
        finally:
            os.chdir(before)


if __name__ == "__main__":
    unittest.main()
