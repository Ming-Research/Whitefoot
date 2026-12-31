#!/usr/bin/env python3
"""Check the workflow reservation on hosted Linux with real scopes and checks."""

from contextlib import ExitStack, contextmanager, redirect_stderr
import errno
import importlib.util
import io
import json
import os
from pathlib import Path
import select
import shutil
import signal
import stat
import subprocess
import sys
import tempfile
import threading
import time
import unittest
import uuid
from unittest.mock import patch


ROOT = Path(__file__).resolve().parents[1]
GUARD = ROOT / "ci/measure-lock.py"
LEGACY = "5f2a0b2710d783e37e6590804ddda4b884d37fe6"
PYTHON = [sys.executable, "-IB"]
WRITER = """
import os, sys
from pathlib import Path
Path('writer.ready').write_text(str(os.getpid()))
if sys.stdin.buffer.read(1) == b'x':
    for path in sys.argv[1:]:
        Path(path).write_text('late write')
"""
LAUNCHER = """
import os, subprocess, sys
from pathlib import Path
Path('launcher.pid').write_text(str(os.getpid()))
writer = subprocess.Popen([sys.executable, '-IB', '-c', *sys.argv[1:]],
                          close_fds=True, start_new_session=True)
raise SystemExit(writer.wait())
"""


def load_guard():
    spec = importlib.util.spec_from_file_location("measure_lock", GUARD)
    guard = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = guard
    spec.loader.exec_module(guard)
    return guard


def step(name):
    text = (ROOT / ".github/workflows/measure.yml").read_text()
    block = text.split(f"      - name: {name}\n", 1)[1].split("\n      - ", 1)[0]
    _, body = block.split("        run: |\n", 1)
    return "\n".join(line[10:] for line in body.splitlines() if line.startswith("          "))


def stop(pid):
    fd = os.pidfd_open(pid)
    try:
        signal.pidfd_send_signal(fd, signal.SIGKILL)
    finally:
        os.close(fd)


class ReservationTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.lock = self.root / "host.lock"
        self.env = os.environ.copy()
        for key in ("WHITEFOOT_CHECK_OWNER", "WHITEFOOT_CHECK_PGID", "WHITEFOOT_CHECK_STAGE_GROUP",
                    "WHITEFOOT_TIME_BUDGET_RECORD"):
            self.env.pop(key, None)
        self.env.update(WHITEFOOT_CHECK_LOCK_DIR=str(self.lock), WHITEFOOT_CHECK_KILL_AFTER="0",
                        WHITEFOOT_TIME_BUDGET_FILE=str(ROOT / ".github/time-budgets.txt"),
                        GITHUB_RUN_ID="original", RUNNER_NAME="first")

    def invoke(self, *command, cwd=None, env=None):
        return subprocess.run(command, cwd=cwd or self.root, env=env or self.env,
                              text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=60)

    def guard(self, *command, **kwargs):
        return self.invoke(*PYTHON, str(GUARD), "run", "prepare", *command, **kwargs)

    def assert_status(self, result, status, message=""):
        self.assertEqual(result.returncode, status, result.stdout)
        self.assertIn(message, result.stdout)

    def ready(self, path, process):
        for _ in range(3000):
            if path.exists() and (content := path.read_text()):
                return int(content)
            self.assertIsNone(process.poll(), "the launcher exited before the writer was ready")
            time.sleep(0.02)
        self.fail(f"the writer did not publish {path}")

    def files(self):
        files = {}
        for path in self.lock.iterdir():
            info = path.lstat()
            if stat.S_ISREG(info.st_mode):
                files[path.name] = (info.st_ino, stat.S_IMODE(info.st_mode),
                                    path.read_bytes() if info.st_mode & stat.S_IRUSR else None)
        return files

    def refuse_marker(self, reason):
        before = self.files()
        self.assert_status(self.guard("touch", "unexpected-write"), 75, reason)
        self.assertEqual(self.files(), before)
        self.assertFalse((self.root / "unexpected-write").exists())

    def workflow(self, wrapper):
        # Use the workflow's actual step commands and the actual harness. Only
        # the measured payload is small enough to run under the process test.
        source = self.root / "remote"
        source.mkdir()
        (self.root / "tmp").mkdir()
        scratch = self.root / "whitefoot-measure-first"
        (source / "measure").mkdir()
        for filename in ("ci/measure.py", ".github/stage-measurement-details.sh"):
            path = source / filename
            path.parent.mkdir()
            shutil.copyfile(ROOT / filename, path)
        (source / "tracked").write_text("original checkout\n")
        (source / "measure/fixture").write_text('''set -eu
case "$MEASURE_PHASE" in
    pieces) echo fixture > "$MEASURE_ROWS" ;;
    prepare) perl "$TEST_WRAPPER" compiler/build true && touch "$SCRATCH/prepared" ;;
esac
''')
        for args in (["init", "-q", "-b", "fixture"], ["add", "."], ["-c", "user.name=Fixture", "-c", "user.email=ci@example.com",
                                                 "commit", "-qm", "fixture"]):
            self.assert_status(self.invoke("git", *args, cwd=source), 0)
        base = self.invoke("git", "rev-parse", "HEAD", cwd=source).stdout.strip()
        self.assert_status(self.invoke("git", "rm", "ci/measure.py", cwd=source), 0)
        self.assert_status(self.invoke("git", "-c", "user.name=Fixture", "-c", "user.email=ci@example.com",
                                       "commit", "-qm", "candidate without harness", cwd=source), 0)
        revision = self.invoke("git", "rev-parse", "HEAD", cwd=source).stdout.strip()
        self.env.update(BASE=base, COMMIT=revision, RUNNER_TEMP=str(self.root / "tmp"),
                        SCRATCH_ROOT=str(self.root), SCRATCH=str(scratch), GITHUB_ENV=str(self.root / "github.env"),
                        MEASURE_GUARD=str(GUARD), MEASURE_REPOSITORY=str(source), GITHUB_WORKFLOW_SHA=base,
                        MEASURE="fixture", ARGUMENTS="", PIECES="", FIRST="1", ROUNDS="1", TEST_WRAPPER=str(wrapper))
        setup = step("Make the checkouts of the base and the scratch directory")
        cleanup = step("Take the checkouts of the base and the scratch directory away")
        prepare = step("Prepare the measurement")
        self.assert_status(self.invoke("bash", "-c", setup), 0)
        return self.root / "candidate", scratch, setup, cleanup, prepare

    def test_killed_guard_and_nested_checks(self):
        historical = self.root / "old-run-check.pl"
        old = self.invoke("git", "show", f"{LEGACY}:.github/run-check.pl", cwd=ROOT)
        self.assert_status(old, 0)
        historical.write_text(old.stdout)
        for wrapper in (historical, ROOT / ".github/run-check.pl"):
            with self.subTest(wrapper=wrapper.name), tempfile.TemporaryDirectory(dir=self.root) as case:
                original_root = self.root
                original_env = self.env.copy()
                self.root = Path(case)
                self.lock = self.root / "host.lock"
                self.env["WHITEFOOT_CHECK_LOCK_DIR"] = str(self.lock)
                try:
                    self.check_surviving_writer(wrapper, check_bad_records=wrapper == historical)
                finally:
                    self.root, self.env = original_root, original_env

    def check_surviving_writer(self, wrapper, *, check_bad_records):
        candidate, scratch, setup, cleanup, prepare = self.workflow(wrapper)
        base = self.root / "tmp/base"
        twin = self.root / "tmp/twin"
        harness = self.root / "harness"
        previous_files = [path / "previous-job-state" for path in (candidate, base, twin, scratch, harness)]
        for file in previous_files:
            file.write_bytes(file.parent.name.encode())

        def previous_state():
            state = {}
            for file in previous_files:
                self.assertTrue(file.is_file(), f"previous job's file disappeared: {file}")
                info = file.parent.stat()
                state[file] = (info.st_dev, info.st_ino, info.st_ctime_ns, file.read_bytes())
            return state

        original_state = previous_state()
        targets = (candidate / "late", base / "late", scratch / "late", harness / "late",
                   self.root / "cache-entry/late")
        targets[-1].parent.mkdir()
        (targets[-1].parent / "in-progress").touch()
        with tempfile.TemporaryFile() as log, subprocess.Popen(
            [*PYTHON, str(GUARD), "run", "prepare", "perl", str(wrapper), "compiler/build",
             *PYTHON, "-c", LAUNCHER, WRITER, *map(str, targets)], cwd=self.root, env=self.env,
            stdin=subprocess.PIPE, stdout=log, stderr=subprocess.STDOUT,
        ) as process:
            writer = None
            try:
                writer = self.ready(self.root / "writer.ready", process)
                nested = int((self.lock / "check/pid").read_text())
                launcher = int((self.root / "launcher.pid").read_text())
                snapshot = self.files()
                old = json.loads((self.lock / "measurement.json").read_text())
                self.assert_status(self.invoke("perl", str(wrapper), "compiler/build", "true"), 75)
                process.kill()
                process.wait(timeout=60)
                stop(nested)
                stop(launcher)
                # Even two independent workflow operations see the same old
                # reservation. The child can write after both attempts finish.
                next_env = self.env | {"GITHUB_RUN_ID": "next", "RUNNER_NAME": "second"}
                self.assert_status(self.invoke("bash", "-c", prepare, env=next_env), 75, "live processes")
                self.assertEqual(previous_state(), original_state)
                self.assert_status(self.invoke("bash", "-c", setup), 75, "live processes")
                self.assertEqual(previous_state(), original_state)
                self.assert_status(self.invoke("bash", "-c", cleanup), 0, "deferred cleanup")
                self.assertEqual(previous_state(), original_state)
                self.assertTrue((candidate / "tracked").is_file())
                self.assertTrue((harness / "ci/measure.py").is_file())
                self.assertEqual(self.files(), snapshot)
                self.assertTrue((targets[-1].parent / "in-progress").is_file())
                self.assertFalse((scratch / "prepared").exists())
                fd = os.pidfd_open(writer)
                try:
                    process.stdin.write(b"x")
                    process.stdin.flush()
                    self.assertTrue(select.select([fd], [], [], 60)[0], "writer did not exit")
                finally:
                    os.close(fd)
                writer = None
                for path in targets:
                    self.assertEqual(path.read_text(), "late write")
                if check_bad_records:
                    self.check_changed_records(old, wrapper)
                recovered = self.invoke("bash", "-c", prepare, env=next_env)
                self.assert_status(recovered, 0, "recovered")
                self.assertIn(old["id"], recovered.stdout)
                self.assertIn('"claimant_runner": "second"', recovered.stdout)
                self.assertIn("released", recovered.stdout)
                self.assertTrue((scratch / "prepared").is_file())
                # Leave Git's initializing marker for both possible results of
                # runner cleanup: a worktree still on disk, and one removed.
                for path in (base, twin):
                    self.assert_status(self.invoke("git", "-C", str(candidate), "worktree", "lock",
                                                   "--reason", "initializing", str(path)), 0)
                shutil.rmtree(twin)
                self.assert_status(self.invoke("bash", "-c", setup), 0)
                self.assertTrue((base / "tracked").is_file())
                self.assertTrue((twin / "tracked").is_file())
                self.assertFalse((candidate / "late").exists())
                self.assertFalse((harness / "late").exists())
                self.assert_status(self.invoke("bash", "-c", cleanup), 0)
                self.assertFalse(scratch.exists())
                self.assertFalse(harness.exists())
            finally:
                if process.poll() is None:
                    process.kill()
                if writer is not None:
                    try:
                        stop(writer)
                    except ProcessLookupError:
                        pass
                log.seek(0)
                if sys.exc_info()[0] is not None:
                    sys.stderr.write(log.read().decode(errors="replace"))

    def check_changed_records(self, original, wrapper):
        marker = self.lock / "measurement.json"
        pid = self.lock / "pid"
        text = marker.read_text()
        pid.write_text(f"{os.getpid()}\n")
        self.refuse_marker("PID and measurement record disagree")
        marker.write_text(json.dumps(original | {"pid": os.getpid(), "start": "0"}))
        self.refuse_marker("has been reused")
        pid.write_text(f"{original['pid']}\n")
        marker.write_text(json.dumps(original | {"scope": original["scope"] | {"parent": "0:0"}}))
        self.refuse_marker("cgroup parent was replaced")
        marker.write_text(text)
        guard = load_guard()
        state = guard.state_directory(self.lock)
        active = state / "active"
        saved = state / "original"
        active.rename(saved)
        shutil.copytree(saved, active)
        self.refuse_marker("reservation directory was replaced")
        shutil.rmtree(active)
        saved.rename(active)

        snapshot = guard.read_lock(self.lock, state)
        original_unlink = Path.unlink
        with ExitStack() as children:
            def replace_before_unlink(path):
                self.assertEqual(path, self.lock)
                original_unlink(path)
                legacy = children.enter_context(subprocess.Popen(
                    ["perl", str(wrapper), "compiler/build", *PYTHON, "-c",
                     "import os, sys; open('legacy.ready', 'w').write(str(os.getpid())); sys.stdin.buffer.read(1)"],
                    cwd=self.root, env=self.env, stdin=subprocess.PIPE,
                    stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                ))
                children.callback(legacy.stdin.close)
                self.ready(self.root / "legacy.ready", legacy)
                self.assertEqual((path / "pid").read_text().strip(), str(legacy.pid))
                original_unlink(path)

            with guard.transitions(self.lock), patch.object(Path, "unlink", replace_before_unlink):
                with self.assertRaisesRegex(guard.Refusal, "replaced before unlink"):
                    guard.retire(self.lock, state, snapshot)
            self.assertFalse(self.lock.is_symlink())
            self.assert_status(self.invoke("perl", str(wrapper), "compiler/build", "true"), 75)
            self.assertEqual(guard.read_reservation(active), snapshot.reservation)
        self.assertFalse(self.lock.exists())

    def test_ambiguous_reservations_and_missing_scope(self):
        self.lock.mkdir(0o700)
        self.refuse_marker("no measurement marker")
        self.lock.rmdir()
        guard = load_guard()
        state = guard.state_directory(self.lock)
        (state / "active").mkdir(0o700, parents=True)
        state.chmod(0o700)
        self.lock.symlink_to(guard.lock_target(state))
        marker = self.lock / "measurement.json"
        marker.write_text("{")
        (self.lock / "pid").write_text("1\n")
        (self.lock / "command").write_text("fixture\n")
        self.refuse_marker("incomplete measurement reservation")
        with marker.open("rb") as unreadable:
            marker.chmod(0)
            self.refuse_marker("reservation file" if os.getuid() == 0 else "Permission denied")
            self.assertEqual(unreadable.read(), b"{")
        self.lock.unlink()
        shutil.rmtree(state)

        # Inject both a scope launch failure and a launch that leaves its
        # command outside the scope. Other tests use the real user manager.
        tools = self.root / "tools"
        tools.mkdir()
        manager = tools / "systemd-run"
        env = self.env | {"PATH": f"{tools}:{self.env['PATH']}"}
        for script, diagnostic in (
            ("exit 1", "scope setup"),
            ('while [ "$1" != -- ]; do shift; done; shift; exec "$@"', "invalid scope path"),
        ):
            manager.write_text(f"#!/bin/sh\n{script}\n")
            manager.chmod(0o700)
            self.assert_status(self.guard("touch", "unexpected-write", env=env), 75, diagnostic)
            self.assertFalse(self.lock.exists())
            self.assertFalse((self.root / "unexpected-write").exists())

    def test_scope_removed_during_population_read(self):
        guard = load_guard()
        entered = "import os, sys; open('ready', 'w').write(str(os.getpid())); sys.stdin.buffer.read(1)"
        with ExitStack() as children:
            process = children.enter_context(subprocess.Popen(
                [*PYTHON, str(GUARD), "run", "prepare", *PYTHON, "-c", entered],
                cwd=self.root, env=self.env, stdin=subprocess.PIPE,
            ))
            children.callback(process.stdin.close)
            self.ready(self.root / "ready", process)
            record = json.loads((self.lock / "measurement.json").read_text())
            scope = guard.scope_path(guard.scope_name(record["id"]), record["scope"]["path"])
            events_path = scope / "cgroup.events"
            process.kill()
            process.wait(timeout=60)

            open_file = io.open
            read_errors = []

            def open_before_removal(path, *args, **kwargs):
                events = open_file(path, *args, **kwargs)
                if path != events_path:
                    return events
                try:
                    process.stdin.close()
                    for _ in range(3000):
                        try:
                            scope.lstat()
                        except FileNotFoundError:
                            break
                        time.sleep(0.02)
                    else:
                        self.fail("systemd did not remove the scope while cgroup.events was open")
                    with self.assertRaises(OSError) as read:
                        events.read()
                    read_errors.append(read.exception.errno)
                    return events
                except BaseException:
                    events.close()
                    raise

            with patch.object(io, "open", open_before_removal):
                self.assertEqual(guard.drained(record), "recorded cgroup removed from its verified parent")
            self.assertEqual(read_errors, [errno.ENODEV])
            self.assert_status(self.guard("true"), 0, "recovered")

    def scope_fixture(self, population):
        guard = load_guard()
        guard.CGROUP = self.root
        host = {"fixture": "host"}
        self.enterContext(patch.object(guard, "host_identity", return_value=host))
        token = uuid.uuid4().hex
        scope = self.root / "parent" / guard.scope_name(token)
        scope.mkdir(parents=True)
        (scope / "cgroup.events").write_text(f"populated {population}\n")
        record = {"host": host, "uid": os.getuid(), "id": token,
                  "scope": {"path": f"/parent/{scope.name}", "identity": guard.directory_identity(scope),
                            "parent": guard.directory_identity(scope.parent)}}
        return guard, record, scope

    @contextmanager
    def substitute_parent(self, parent, other):
        saved = self.root / "saved"
        parent.rename(saved)
        try:
            other.rename(parent)
            try:
                yield
            finally:
                parent.rename(other)
        finally:
            saved.rename(parent)

    def test_population_read_uses_the_verified_scope(self):
        guard, record, scope = self.scope_fixture(1)
        self.enterContext(patch.object(guard, "DRAIN_WAIT", 0))
        events = scope / "cgroup.events"
        parent = scope.parent
        other = self.root / "other"
        (other / scope.name).mkdir(parents=True)
        (other / scope.name / events.name).write_text("populated 0\n")
        open_file = io.open
        substitutions = []

        def open_during_substitution(path, *args, **kwargs):
            if path != events:
                return open_file(path, *args, **kwargs)
            with self.substitute_parent(parent, other):
                substitutions.append(path)
                return open_file(path, *args, **kwargs)

        with patch.object(io, "open", open_during_substitution):
            with self.assertRaisesRegex(guard.Refusal, "live processes"):
                guard.drained(record)
        self.assertEqual(substitutions, [events])

    def test_missing_scope_lookup_uses_the_verified_parent(self):
        guard, record, scope = self.scope_fixture(1)
        self.enterContext(patch.object(guard, "DRAIN_WAIT", 0))
        events = scope / "cgroup.events"
        other = self.root / "other"
        other.mkdir()
        open_file = io.open
        reads = []
        substitutions = []

        def unavailable(path, *args, **kwargs):
            if path == events:
                reads.append(path)
                raise OSError(errno.ENODEV, "injected population error")
            return open_file(path, *args, **kwargs)

        def substitute_on_lookup(lookup):
            def inspect(path, *args, **kwargs):
                if not reads or path not in (scope.name, scope, str(scope)):
                    return lookup(path, *args, **kwargs)
                with self.substitute_parent(scope.parent, other):
                    substitutions.append(path)
                    return lookup(path, *args, **kwargs)
            return inspect

        with (
            patch.object(io, "open", unavailable),
            patch.object(os, "stat", substitute_on_lookup(os.stat)),
            patch.object(os, "lstat", substitute_on_lookup(os.lstat)),
        ):
            with self.assertRaisesRegex(guard.Refusal, "injected population error"):
                guard.drained(record)
        self.assertEqual(reads, [events])
        self.assertEqual(len(substitutions), 1)

    def test_drain_requires_positive_evidence(self):
        guard, record, scope = self.scope_fixture(0)
        self.enterContext(patch.object(guard, "DRAIN_WAIT", 0))
        events = scope / "cgroup.events"
        self.assertEqual(guard.drained(record), "recorded cgroup reports populated 0")
        open_file = io.open

        def unavailable(path, *args, **kwargs):
            if path == events:
                raise OSError(errno.ENODEV, "No such device")
            return open_file(path, *args, **kwargs)

        with patch.object(io, "open", unavailable):
            with self.assertRaisesRegex(guard.Refusal, r"cgroup\.events"):
                guard.drained(record)
        saved = self.root / "saved"
        scope.rename(saved)
        scope.mkdir()
        (scope / events.name).write_text("populated 0\n")
        with self.assertRaisesRegex(guard.Refusal, "cgroup was replaced"):
            guard.drained(record)

    def test_draining_scope_is_reread(self):
        # The kernel can keep an exited process in its scope for a few
        # milliseconds, so the scope reads as populated before it empties.
        guard, record, scope = self.scope_fixture(1)
        events = scope / "cgroup.events"

        def empty_later():
            time.sleep(0.05)
            next_events = scope / "events.next"
            next_events.write_text("populated 0\n")
            os.replace(next_events, events)

        emptying = threading.Thread(target=empty_later)
        emptying.start()
        try:
            self.assertEqual(guard.drained(record), "recorded cgroup reports populated 0")
        finally:
            emptying.join()

    def test_unreadable_listed_scope_is_reread(self):
        # Removal of a scope can make cgroup.events unreadable while the
        # parent still lists the scope.
        guard, record, scope = self.scope_fixture(0)
        events = scope / "cgroup.events"
        open_file = io.open
        reads = []

        def unavailable_first(path, *args, **kwargs):
            if path == events:
                reads.append(path)
                if len(reads) <= 3:
                    raise OSError(errno.ENODEV, "No such device")
            return open_file(path, *args, **kwargs)

        with patch.object(io, "open", unavailable_first):
            self.assertEqual(guard.drained(record), "recorded cgroup reports populated 0")
        self.assertEqual(len(reads), 4)

    def test_scope_that_stays_live_is_refused_after_the_wait(self):
        guard, record, scope = self.scope_fixture(1)
        events = scope / "cgroup.events"
        self.enterContext(patch.object(guard, "DRAIN_WAIT", 0.3, create=True))
        started = time.monotonic()
        with self.assertRaisesRegex(guard.Refusal, "live processes"):
            guard.drained(record)
        self.assertGreaterEqual(time.monotonic() - started, 0.3)
        events.write_text("populated 0\n")
        open_file = io.open

        def unavailable(path, *args, **kwargs):
            if path == events:
                raise OSError(errno.ENODEV, "No such device")
            return open_file(path, *args, **kwargs)

        started = time.monotonic()
        with patch.object(io, "open", unavailable):
            with self.assertRaisesRegex(guard.Refusal, r"cgroup\.events"):
                guard.drained(record)
        self.assertGreaterEqual(time.monotonic() - started, 0.3)

    def test_non_transient_failures_are_not_reread(self):
        guard, record, scope = self.scope_fixture(1)
        events = scope / "cgroup.events"
        self.enterContext(patch.object(guard, "DRAIN_WAIT", 5, create=True))
        open_file = io.open
        reads = []

        def fail(path, *args, **kwargs):
            if path == events:
                reads.append(path)
                raise OSError(errno.EIO, "injected I/O failure")
            return open_file(path, *args, **kwargs)

        started = time.monotonic()
        with patch.object(io, "open", fail):
            with self.assertRaisesRegex(OSError, "injected I/O failure"):
                guard.drained(record)
        self.assertLess(time.monotonic() - started, 1)
        self.assertEqual(len(reads), 1)
        scope.rename(self.root / "saved")
        scope.mkdir()
        (scope / events.name).write_text("populated 1\n")
        started = time.monotonic()
        with self.assertRaisesRegex(guard.Refusal, "cgroup was replaced"):
            guard.drained(record)
        self.assertLess(time.monotonic() - started, 1)

    def test_drain_rechecks_parent_after_population_read(self):
        guard, record, scope = self.scope_fixture(0)
        events = scope / "cgroup.events"
        parent = scope.parent
        saved = self.root / "saved"
        open_file = io.open

        def open_before_parent_replacement(path, *args, **kwargs):
            stream = open_file(path, *args, **kwargs)
            if path == events:
                parent.rename(saved)
                parent.mkdir()
            return stream

        with patch.object(io, "open", open_before_parent_replacement):
            with self.assertRaisesRegex(guard.Refusal, "cgroup parent was replaced"):
                guard.drained(record)

    def test_interrupted_checkout_reuses_one_repository(self):
        wrapper = ROOT / ".github/run-check.pl"
        candidate, _, setup, _, _ = self.workflow(wrapper)
        fifo = self.root / "checkout-fifo"
        os.mkfifo(fifo)
        gate = os.open(fifo, os.O_RDWR | os.O_CLOEXEC)
        self.addCleanup(os.close, gate)
        helper = self.root / "checkout-writer.py"
        helper.write_text(WRITER + "\nraise SystemExit(42)\n")
        leftover = candidate / ".git/refs/remotes/origin/fixture.lock"
        hook = candidate / ".git/hooks/post-checkout"
        hook.write_text('#!/bin/sh\nexec python3 -IB "$CHECKOUT_WRITER" "$CHECKOUT_LEFTOVER" < "$CHECKOUT_FIFO"\n')
        hook.chmod(0o700)
        env = self.env | {"CHECKOUT_WRITER": str(helper), "CHECKOUT_LEFTOVER": str(leftover),
                          "CHECKOUT_FIFO": str(fifo)}
        guard = load_guard()
        with tempfile.TemporaryFile() as log, subprocess.Popen(
            ["bash", "-c", setup], cwd=self.root, env=env, stdout=log, stderr=subprocess.STDOUT,
        ) as process:
            writer = None
            try:
                writer = self.ready(candidate / "writer.ready", process)
                old = json.loads((self.lock / "measurement.json").read_text())
                self.assertEqual(old["phase"], "setup")
                process.kill()
                process.wait(timeout=60)
                self.assert_status(self.invoke("bash", "-c", setup), 75, "live processes")
                self.assertFalse(leftover.exists())
                os.write(gate, b"x")
                for _ in range(3000):
                    try:
                        guard.drained(old)
                    except guard.Refusal as error:
                        self.assertIn("live processes", str(error))
                        time.sleep(0.02)
                    else:
                        break
                else:
                    self.fail("the interrupted checkout scope did not drain")
                writer = None
                self.assertEqual(leftover.read_text(), "late write")
                # The next fetch needs the ref lock left by the old setup.
                remote = self.root / "remote"
                self.assert_status(self.invoke("git", "-c", "user.name=Fixture", "-c", "user.email=ci@example.com",
                                               "commit", "--allow-empty", "-qm", "next candidate", cwd=remote), 0)
                revision = self.invoke("git", "rev-parse", "HEAD", cwd=remote).stdout.strip()
                recovered = self.invoke("bash", "-c", setup, env=self.env | {"COMMIT": revision})
                self.assert_status(recovered, 0, "recovered")
                self.assertIn(old["id"], recovered.stdout)
                self.assertEqual(self.invoke("git", "rev-parse", "HEAD", cwd=candidate).stdout.strip(), revision)
                self.assertCountEqual((path for path in self.root.rglob(".git") if path.is_dir()),
                                      (remote / ".git", candidate / ".git"))
                self.assertFalse(leftover.exists())
            finally:
                if process.poll() is None:
                    process.kill()
                if writer is not None:
                    try:
                        stop(writer)
                    except ProcessLookupError:
                        pass
                log.seek(0)
                if sys.exc_info()[0] is not None:
                    sys.stderr.write(log.read().decode(errors="replace"))

    def test_reused_checkout_prunes_deleted_refs(self):
        candidate, _, setup, _, _ = self.workflow(ROOT / ".github/run-check.pl")
        remote = self.root / "remote"
        ref = "refs/remotes/origin/fixture"
        self.assert_status(self.invoke("git", "rev-parse", "--verify", ref, cwd=candidate), 0)
        self.assert_status(self.invoke("git", "checkout", "--quiet", "--detach", cwd=remote), 0)
        self.assert_status(self.invoke("git", "update-ref", "-d", "refs/heads/fixture", cwd=remote), 0)
        self.assert_status(self.invoke("git", "update-ref", "refs/heads/fixture/next", self.env["BASE"], cwd=remote), 0)
        reuse_marker = candidate / ".git/fixture-reused"
        reuse_marker.touch()

        self.assert_status(self.invoke("bash", "-c", setup), 0)
        self.assertTrue(reuse_marker.is_file())
        refs = self.invoke("git", "for-each-ref", "--format=%(refname) %(objectname)", "refs/remotes/origin", cwd=candidate)
        self.assert_status(refs, 0)
        self.assertEqual(refs.stdout.strip(), f"{ref}/next {self.env['BASE']}")

    def test_competing_fresh_guards(self):
        payload = "import sys; open('entered-' + sys.argv[1], 'x').close(); sys.stdin.buffer.read(1)"
        with ExitStack() as children:
            contenders = [children.enter_context(subprocess.Popen(
                [*PYTHON, str(GUARD), "run", "prepare", *PYTHON, "-c", payload, str(i)], cwd=self.root,
                env=self.env, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            )) for i in range(2)]
            try:
                for _ in range(3000):
                    if any(child.poll() is not None for child in contenders):
                        break
                    time.sleep(0.02)
                losers = [child for child in contenders if child.poll() is not None]
                self.assertEqual(len(losers), 1, "one competing acquisition must be refused")
                loser = losers[0]
                self.assertEqual(loser.returncode, 75, loser.communicate(timeout=60)[0])
                winner = next(child for child in contenders if child is not loser)
                output, _ = winner.communicate(b"x", timeout=60)
                self.assertEqual(winner.returncode, 0, output)
                self.assertEqual(len(list(self.root.glob("entered-*"))), 1, output)
            finally:
                for child in contenders:
                    if child.poll() is None:
                        child.stdin.close()
                        child.kill()
        self.assertFalse(self.lock.exists())

    def test_exited_launcher_cannot_publish(self):
        guard = load_guard()
        with subprocess.Popen(["sleep", "30"]) as launcher:
            _, start = guard.process_identity(launcher.pid)
            record = dict.fromkeys(guard.JOB_FIELDS, "fixture") | {
                "id": uuid.uuid4().hex, "pid": launcher.pid, "start": start,
                "scope": {"path": "fixture"},
            }
            launcher.kill()
            launcher.wait(timeout=60)
        sentinel = self.root / "next-job-directory"
        sentinel.mkdir()
        with self.assertRaisesRegex(guard.Refusal, "launcher exited before admission"):
            guard.reserve(self.lock, record, ["rmdir", str(sentinel)])
        self.assertTrue(sentinel.is_dir())
        self.assertFalse(self.lock.exists())

    def test_completed_work_keeps_status_during_release_contention(self):
        guard = load_guard()
        payload = "import os, sys; open('ready', 'w').write(str(os.getpid())); sys.stdin.buffer.read(1); print('result')"
        with subprocess.Popen([*PYTHON, str(GUARD), "run", "time", *PYTHON, "-c", payload],
                              env=self.env, cwd=self.root, stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT) as process:
            try:
                self.ready(self.root / "ready", process)
                with guard.transitions(self.lock):
                    output, _ = process.communicate(b"x", timeout=60)
                    self.assertEqual(process.returncode, 0, output)
                    self.assertIn(b"result", output)
                    self.assertIn(b"retained", output)
                    self.assertIn(b"another guard is changing the reservation", output)
                    self.assertTrue(self.lock.is_dir())
            finally:
                if process.poll() is None:
                    process.stdin.close()
                    process.kill()
        self.assert_status(self.guard("true"), 0, "recovered")

    def test_release_failures_report_the_operation_and_keep_payload_status(self):
        guard = load_guard()
        self.assert_status(self.guard("sh", "-c", "exit 42"), 42, "released")
        inject = """
from contextlib import ExitStack, contextmanager
import errno, io, runpy, sys
from pathlib import Path
from unittest.mock import patch

guard = runpy.run_path(sys.argv[1])
method, status = sys.argv[2:]

def fail(*args):
    raise OSError(errno.ENODEV, 'injected I/O failure')

def fail_published_read(lock, state):
    if lock.is_symlink():
        raise OSError(errno.EIO, 'injected I/O failure')
    return guard['read_lock'](lock, state)

open_file = io.open

def open_population_file(path, *args, **kwargs):
    stream = open_file(path, *args, **kwargs)
    if isinstance(path, Path) and path.name == 'cgroup.events':
        def fail_population_read():
            raise OSError(errno.EIO, 'injected I/O failure')
        stream.read = fail_population_read
    return stream

@contextmanager
def fail_on_exit(lock):
    with guard['transitions'](lock) as state:
        yield state
    fail()

target, fault = {
    'read': ('read_lock', fail_published_read),
    'leave': ('transitions', fail_on_exit),
}.get(method, (method, fail))
with ExitStack() as controls:
    if method == 'population':
        controls.enter_context(patch.object(io, 'open', open_population_file))
        command = [sys.executable, '-IB', 'hold-population.py', status]
    else:
        controls.enter_context(patch.dict(guard['run'].__globals__, {target: fault}))
        command = ['sh', '-c', f'exit {status}']
    raise SystemExit(guard['main'](['run', 'prepare', *command]))
"""
        cases = (("read", "read reservation", 42, "release refused", True),
                 ("transitions", "enter transition", 0, "retained", True),
                 ("population", "inspect cgroup", 42, "retained", True),
                 ("retire", "retire reservation", 0, "retained", True),
                 ("retire_record", "clean detached reservation", 42, "release cleanup failed", False),
                 ("leave", "leave transition", 0, "release cleanup failed", False))
        for method, operation, status, event, linked in cases:
            with self.subTest(operation=operation):
                command = [*PYTHON, "-c", inject, str(GUARD), method, str(status)]
                if method == "population":
                    result = self.invoke_with_population_writer(*command)
                else:
                    result = self.invoke(*command)
                had_link = self.lock.is_symlink()
                detached = (guard.state_directory(self.lock) / "active").is_dir()
                self.assert_status(self.guard("true"), 0, "recovered" if had_link or detached else "released")
                self.assert_status(result, status or 75, f"measure-lock: {event}")
                self.assertEqual(had_link, linked, result.stdout)
                acquired = self.guard_events(result.stdout, "acquired")[0]
                [failure] = self.guard_events(result.stdout, event)
                self.assertEqual(failure["id"], acquired["id"])
                self.assertEqual(failure["phase"], "prepare")
                self.assertEqual(failure["operation"], operation)
                if method == "population":
                    scope = guard.scope_path(guard.scope_name(acquired["id"]), acquired["scope"]["path"])
                    events = scope / "cgroup.events"
                    self.assertIn(f"[Errno {errno.EIO}] read cgroup population: injected I/O failure",
                                  failure["reason"])
                    self.assertIn(str(events), failure["reason"])
                else:
                    error = errno.EIO if method == "read" else errno.ENODEV
                    self.assertEqual(failure["reason"], f"[Errno {error}] injected I/O failure")

        result = self.invoke(*PYTHON, "-c", inject, str(GUARD), "read", "42")
        old = json.loads((self.lock / "measurement.json").read_text())
        self.assertEqual(self.guard_events(result.stdout, "acquired")[0]["id"], old["id"])
        pid = os.getpid()
        _, started = guard.process_identity(pid)
        claimant = {"pid": pid, "start": started}
        output = io.StringIO()
        with redirect_stderr(output), patch.object(guard, "retire_record", side_effect=OSError(errno.EIO, "record cleanup failed")):
            with self.assertRaisesRegex((guard.Refusal, OSError), "record cleanup failed"):
                guard.reserve(self.lock, claimant, ["true"])
        self.assertFalse(self.lock.is_symlink())
        self.assert_status(self.guard("true"), 0, "recovered")
        [failure] = self.guard_events(output.getvalue(), "release cleanup failed")
        self.assertEqual(failure["id"], old["id"])
        self.assertEqual(failure["operation"], "clean detached reservation")

    def invoke_with_population_writer(self, *command):
        # Keep a descendant in the scope after the payload returns its status.
        helper = self.root / "hold-population.py"
        helper.write_text("""
from pathlib import Path
import subprocess, sys, time

if len(sys.argv) == 1:
    for _ in range(6000):
        if Path('population-writer.stop').exists():
            break
        time.sleep(0.02)
else:
    writer = subprocess.Popen([sys.executable, '-IB', __file__], stdin=subprocess.DEVNULL,
                              stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    Path('population-writer.pid').write_text(str(writer.pid))
    raise SystemExit(int(sys.argv[1]))
""")
        pid_file = self.root / "population-writer.pid"
        stop_file = self.root / "population-writer.stop"
        fd = None
        try:
            result = self.invoke(*command)
            self.assertTrue(pid_file.is_file(), result.stdout)
            fd = os.pidfd_open(int(pid_file.read_text()))
            return result
        finally:
            stop_file.touch()
            if fd is not None:
                try:
                    self.assertTrue(select.select([fd], [], [], 60)[0], "population writer did not exit")
                finally:
                    os.close(fd)

    def guard_events(self, output, event):
        prefix = f"measure-lock: {event} {self.lock} "
        return [json.loads(line[len(prefix):]) for line in output.splitlines() if line.startswith(prefix)]

    def test_interruption_before_publication(self):
        guard = load_guard()
        pending_script = """
import os, runpy, signal, sys
from pathlib import Path
guard = runpy.run_path(sys.argv[1])
with guard['transitions'](Path(sys.argv[2])) as state:
    (state / 'pending').mkdir(0o700)
    (state / 'pending' / 'pid').write_text('partial')
    os.kill(os.getpid(), signal.SIGKILL)
"""
        stopped = self.invoke(*PYTHON, "-c", pending_script, str(GUARD), str(self.lock))
        self.assert_status(stopped, -signal.SIGKILL)
        self.assert_status(self.guard("true"), 0, "released")
        state = guard.state_directory(self.lock)
        self.assertFalse((state / "pending").exists())

    def test_lost_publication_preserves_legacy_lock(self):
        guard = load_guard()
        owner = os.getpid()
        _, start = guard.process_identity(owner)
        record = dict.fromkeys(guard.JOB_FIELDS, "fixture") | {
            "id": uuid.uuid4().hex, "version": 1, "pid": owner, "start": start, "uid": os.getuid(),
            "host": guard.host_identity(), "scope": dict.fromkeys(("path", "identity", "parent"), "fixture"),
        }
        symlink_to = Path.symlink_to
        inode = None

        def legacy_wins(path, target):
            nonlocal inode
            self.assertEqual(path, self.lock)
            # The legacy mkdir wins before it has published its PID.
            path.mkdir(0o700)
            inode = path.stat().st_ino
            symlink_to(path, target)

        with patch.object(Path, "symlink_to", legacy_wins):
            with self.assertRaisesRegex(guard.Refusal, "another check acquired"):
                guard.reserve(self.lock, record, ["true"])
        self.assertEqual(self.lock.stat().st_ino, inode)
        self.assertEqual(list(self.lock.iterdir()), [])
        self.assert_status(self.guard("true"), 75, "no measurement marker")
        self.lock.rmdir()
        self.assertFalse((guard.state_directory(self.lock) / "active").exists(),
                         "the losing claimant left its unpublished reservation")
        self.assert_status(self.guard("true"), 0, "released")

    def test_interrupted_retirement_preserves_successor(self):
        guard = load_guard()
        state_dir = guard.state_directory(self.lock)
        entered = "import os, sys; open('ready', 'w').write(str(os.getpid())); sys.stdin.buffer.read(1)"
        with tempfile.TemporaryFile() as log, subprocess.Popen(
            [*PYTHON, str(GUARD), "run", "prepare", *PYTHON, "-c", entered], env=self.env, cwd=self.root,
            stdin=subprocess.PIPE, stdout=log, stderr=subprocess.STDOUT,
        ) as process:
            pid = self.ready(self.root / "ready", process)
            published = guard.read_lock(self.lock, state_dir)
            fd = os.pidfd_open(pid)
            try:
                process.kill()
                process.wait(timeout=60)
                process.stdin.write(b"x")
                process.stdin.flush()
                self.assertTrue(select.select([fd], [], [], 60)[0], "scope member did not exit")
            finally:
                os.close(fd)
        cut = """
import os, runpy, shutil, signal, sys
from pathlib import Path
guard = runpy.run_path(sys.argv[1])
lock = Path(sys.argv[2])
with guard['transitions'](lock) as state:
    old = guard['read_lock'](lock, state)
    guard['drained'](old.reservation.record)
    guard['owner_exited'](old.reservation.record)
    shutil.rmtree = lambda path: os.kill(os.getpid(), signal.SIGKILL)
    guard['retire'](lock, state, old)
"""
        self.assert_status(self.invoke(*PYTHON, "-c", cut, str(GUARD), str(self.lock)), -signal.SIGKILL)
        retired = state_dir / "retired"
        self.assertTrue(retired.is_dir())
        self.assertFalse(self.lock.exists())
        with guard.transitions(self.lock) as state:
            self.lock.mkdir(0o700)
            (self.lock / "pid").write_text("successor\n")
            before = self.files()
            with self.assertRaisesRegex(guard.Refusal, "no measurement marker"):
                guard.retire(self.lock, state, published)
            self.assertEqual(self.files(), before)
        self.assertFalse(retired.exists())
        shutil.rmtree(self.lock)
        self.assert_status(self.guard("true"), 0, "released")


if __name__ == "__main__":
    # systemd makes this directory where it runs the machine. The build machine's
    # check of a batch confines the tests in a sandbox, where it does not reach.
    if not Path("/run/systemd/system").is_dir():
        print("test-measure-lock is skipped: the scopes it makes need systemd")
        sys.exit(0)
    unittest.main()
