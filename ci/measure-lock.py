#!/usr/bin/env python3
"""Reserve the check lock while a measurement phase uses shared files.

The legacy lock name excludes ordinary checks, including older revisions.
A symlink occupies that name while the reservation is stored privately.
The transition lock serializes changes to that name by measurement guards.
Only the kernel cgroup records whether the phase can still have writers.
The kernel can keep a just-exited process in its cgroup for a few milliseconds,
so a scope that still reads as populated or as unreadable is read again for up
to DRAIN_WAIT before the reservation is kept.

To remove the lock by hand after an uncatchable stop, first take the transition
`flock` (`${lock}.measure/transition`, where `lock` is the check lock directory),
making `${lock}.measure` with mode 0700 as the runner user if it is missing, and
keep that file in place so that guards and operators lock the same inode. A
reservation can outlive its recorded PID: confirm that its writers have exited
and that the directory still belongs to it, then remove the symbolic link to
`${lock}.measure/active` itself. The guard cleans up the detached record.
"""

from contextlib import contextmanager
from dataclasses import dataclass
import errno
import fcntl
import io
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import stat
import subprocess
import sys
import time
import uuid


CGROUP = Path("/sys/fs/cgroup")
RECORD = "measurement.json"
BUSY = 75
DRAIN_WAIT = 1.0
DRAIN_POLL = 0.005
TOKEN = re.compile(r"[0-9a-f]{32}\Z")
HOST_FIELDS = ("boot", "pid_namespace", "mount_namespace", "cgroup_namespace", "hierarchy")
JOB_FIELDS = ("run", "attempt", "job", "revision", "runner", "phase")


class Refusal(Exception):
    """The evidence does not authorize changing the shared files."""


class StillDraining(Refusal):
    """The scope may still be emptying: it reads as populated, or as unreadable while listed."""


class TransitionBusy(Refusal):
    """A different claimant is inspecting or updating the lock name."""


class RetirementCleanupError(Refusal):
    """Discarding the detached reservation failed after the lock was removed."""


def file_identity(info):
    return f"{info.st_dev}:{info.st_ino}"


def directory_identity(path, private=False):
    info = path.lstat()
    if not stat.S_ISDIR(info.st_mode):
        raise Refusal(f"{path} is not a directory")
    if private and (info.st_uid != os.getuid() or stat.S_IMODE(info.st_mode) != 0o700):
        raise Refusal(f"{path} is not a private directory of this user")
    return file_identity(info)


@contextmanager
def opened_directory(path, *, dir_fd=None):
    fd = os.open(path, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW, dir_fd=dir_fd)
    try:
        yield fd
    finally:
        os.close(fd)


def host_identity():
    with Path("/proc/self/mountinfo").open() as mounts:
        for line in mounts:
            location, filesystem = line.split(" - ", 1)
            if location.split()[3:5] == ["/", str(CGROUP)] and filesystem.split()[0] == "cgroup2":
                break
        else:
            raise Refusal("the full cgroup v2 hierarchy is not visible")
    return dict(zip(HOST_FIELDS, (
        Path("/proc/sys/kernel/random/boot_id").read_text().strip(),
        os.readlink("/proc/self/ns/pid"), os.readlink("/proc/self/ns/mnt"),
        os.readlink("/proc/self/ns/cgroup"), directory_identity(CGROUP),
    )))


def scope_name(token):
    return f"whitefoot-measure-{token}.scope"


def scope_path(name, relative):
    path = Path(relative)
    if not path.is_absolute() or str(path) != relative or ".." in path.parts or path.name != name:
        raise Refusal("invalid scope path in cgroup evidence")
    return CGROUP / path.relative_to("/")


def populated(path, scope_fd):
    events_path = path / "cgroup.events"

    def open_events(_path, flags):
        return os.open(events_path.name, flags | os.O_NOFOLLOW, dir_fd=scope_fd)

    try:
        with io.open(events_path, opener=open_events) as events:
            rows = events.read().splitlines()
    except OSError as error:
        raise OSError(error.errno, f"read cgroup population: {error.strerror}", events_path) from error
    values = [row for row in rows if row.split()[:1] == ["populated"]]
    if values not in (["populated 0"], ["populated 1"]):
        raise Refusal(f"invalid population record at {path}")
    return values == ["populated 1"]


def own_scope(token):
    records = Path("/proc/self/cgroup").read_text().splitlines()
    paths = [line[3:] for line in records if line.startswith("0::")]
    if len(paths) != 1:
        raise Refusal("cannot verify the phase's cgroup membership")
    path = scope_path(scope_name(token), paths[0])
    with opened_directory(path.parent) as parent_fd:
        parent = file_identity(os.fstat(parent_fd))
        with opened_directory(path.name, dir_fd=parent_fd) as scope_fd:
            identity = file_identity(os.fstat(scope_fd))
            if not populated(path, scope_fd):
                raise Refusal("cannot verify the phase's live cgroup")
            info = os.stat(path.name, dir_fd=parent_fd, follow_symlinks=False)
            if file_identity(info) != identity or directory_identity(path.parent) != parent:
                raise Refusal("cannot verify the identity of the phase's live cgroup")
    return {"path": paths[0], "identity": identity, "parent": parent}


def scope_drain_evidence(path, parent_fd, identity):
    try:
        with opened_directory(path.name, dir_fd=parent_fd) as scope_fd:
            if file_identity(os.fstat(scope_fd)) != identity:
                raise Refusal("recorded cgroup was replaced")
            try:
                live = populated(path, scope_fd)
            except OSError as error:
                if error.errno != errno.ENODEV:
                    raise
                unavailable = error
            else:
                if live:
                    raise StillDraining("recorded scope still has live processes")
                info = os.stat(path.name, dir_fd=parent_fd, follow_symlinks=False)
                if file_identity(info) != identity:
                    raise Refusal("recorded cgroup changed during inspection")
                return "recorded cgroup reports populated 0"
    except FileNotFoundError as error:
        unavailable = error
    # An open cgroup.events can return ENODEV as systemd removes its scope.
    # Only absence in the verified parent establishes removal.
    try:
        os.stat(path.name, dir_fd=parent_fd, follow_symlinks=False)
    except FileNotFoundError:
        return "recorded cgroup removed from its verified parent"
    if isinstance(unavailable, OSError) and unavailable.errno == errno.ENODEV:
        raise StillDraining(
            f"recorded cgroup changed or became unreadable during inspection: {unavailable}") from unavailable
    raise Refusal(f"recorded cgroup changed or became unreadable during inspection: {unavailable}") from unavailable


def drained(record):
    if record["host"] != host_identity() or record["uid"] != os.getuid():
        raise Refusal("recorded host, namespace or user identity differs")
    scope = record["scope"]
    path = scope_path(scope_name(record["id"]), scope["path"])
    with opened_directory(path.parent) as parent_fd:
        if file_identity(os.fstat(parent_fd)) != scope["parent"]:
            raise Refusal("recorded cgroup parent was replaced")
        deadline = time.monotonic() + DRAIN_WAIT
        while True:
            try:
                evidence = scope_drain_evidence(path, parent_fd, scope["identity"])
                break
            except StillDraining:
                if time.monotonic() >= deadline:
                    raise
                time.sleep(DRAIN_POLL)
        if directory_identity(path.parent) != scope["parent"]:
            raise Refusal("recorded cgroup parent was replaced")
        return evidence


def process_identity(pid):
    # comm may contain spaces and parentheses. Start time is field 22.
    fields = Path(f"/proc/{pid}/stat").read_text().rsplit(") ", 1)[-1].split()
    if len(fields) < 20 or not fields[19].isdigit():
        raise Refusal(f"cannot read start time of PID {pid}")
    return fields[0], fields[19]


def owner_exited(record):
    pid = record["pid"]
    try:
        _, current = process_identity(pid)
    except FileNotFoundError:
        try:
            os.kill(pid, 0)
        except ProcessLookupError:
            return
        raise Refusal(f"recorded owner PID {pid} exists but its identity is unavailable")
    if current == record["start"]:
        raise Refusal(f"recorded owner PID {pid} is still present")
    raise Refusal(f"recorded owner PID {pid} has been reused")


def check_launcher(record):
    try:
        state, current = process_identity(record["pid"])
    except FileNotFoundError as error:
        raise Refusal("phase launcher exited before admission") from error
    if state in ("X", "Z"):
        raise Refusal("phase launcher exited before admission")
    if current != record["start"]:
        raise Refusal("phase launcher PID changed before admission")


def has_strings(value, keys):
    return isinstance(value, dict) and all(isinstance(value.get(key), str) and value[key] for key in keys)


@dataclass(frozen=True)
class Snapshot:
    identity: str
    files: tuple
    record: dict


@dataclass(frozen=True)
class Published:
    link_identity: str
    reservation: Snapshot


def read_record_file(directory, name):
    fd = os.open(name, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=directory)
    with os.fdopen(fd) as file:
        info = os.fstat(file.fileno())
        if not stat.S_ISREG(info.st_mode) or info.st_uid != os.getuid() or not info.st_mode & stat.S_IRUSR:
            raise Refusal(f"{name} is not a readable reservation file of this user")
        return file.read()


def read_reservation(path):
    try:
        identity = directory_identity(path, private=True)
    except FileNotFoundError:
        return None
    directory = os.open(path, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    try:
        if file_identity(os.fstat(directory)) != identity:
            raise Refusal("lock directory was replaced during inspection")
        try:
            marker = read_record_file(directory, RECORD)
        except FileNotFoundError:
            raise Refusal("no measurement marker (ordinary check or incomplete reservation)")
        try:
            pid = read_record_file(directory, "pid")
            command = read_record_file(directory, "command")
            record = json.loads(marker)
        except (FileNotFoundError, ValueError) as error:
            raise Refusal(f"incomplete measurement reservation: {error}") from error
    finally:
        os.close(directory)
    if (not has_strings(record, ("id", "start", "lock_identity", *JOB_FIELDS)) or record.get("version") != 1
            or not TOKEN.fullmatch(record["id"]) or not record["start"].isdigit()
            or type(record.get("pid")) is not int or not 0 < record["pid"] <= 2**31 - 1
            or type(record.get("uid")) is not int or not has_strings(record.get("host"), HOST_FIELDS)
            or not has_strings(record.get("scope"), ("path", "identity", "parent")) or not command.strip()):
        raise Refusal("incomplete or invalid measurement record")
    if pid != f"{record['pid']}\n":
        raise Refusal("legacy PID and measurement record disagree")
    if record["lock_identity"] != identity:
        raise Refusal("measurement reservation directory was replaced")
    if directory_identity(path, private=True) != identity:
        raise Refusal("lock directory was replaced during inspection")
    return Snapshot(identity, (marker, pid, command), record)


def state_directory(lock):
    return lock.with_name(lock.name + ".measure")


def lock_target(state):
    return Path(state.name) / "active"


def read_lock(lock, state):
    try:
        info = lock.lstat()
    except FileNotFoundError:
        return None
    if stat.S_ISDIR(info.st_mode):
        raise Refusal("no measurement marker (ordinary check or unsupported reservation)")
    if not stat.S_ISLNK(info.st_mode) or info.st_uid != os.getuid():
        raise Refusal("host lock is not a measurement link of this user")
    if os.readlink(lock) != str(lock_target(state)):
        raise Refusal("host lock points outside its measurement reservation")
    directory_identity(state, private=True)
    reservation = read_reservation(state / "active")
    if reservation is None:
        raise Refusal("measurement lock has no reservation directory")
    identity = file_identity(info)
    if file_identity(lock.lstat()) != identity:
        raise Refusal("measurement link was replaced during inspection")
    return Published(identity, reservation)


def log(event, lock, record=None, **details):
    if record is not None:
        details.update({field: record[field] for field in ("id", "pid", "start", *JOB_FIELDS)})
        details["scope"] = record["scope"]
    print(f"measure-lock: {event} {lock} {json.dumps(details, sort_keys=True)}", file=sys.stderr, flush=True)


def log_retirement_failure(lock, record, operation, error, *, released=False):
    if isinstance(error, RetirementCleanupError):
        operation = "clean detached reservation"
        released = True
    event = "release cleanup failed" if released else "retained"
    log(event, lock, record, operation=operation, reason=str(error))


@contextmanager
def transitions(lock):
    state = state_directory(lock)
    state.mkdir(0o700, exist_ok=True)
    directory_identity(state, private=True)
    fd = os.open(state / "transition", os.O_RDWR | os.O_CREAT | os.O_NOFOLLOW, 0o600)
    try:
        info = os.fstat(fd)
        if not stat.S_ISREG(info.st_mode) or info.st_uid != os.getuid():
            raise Refusal("invalid transition lock file")
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError as error:
            raise TransitionBusy("another guard is changing the reservation") from error
        for name in ("pending", "retired"):
            path = state / name
            try:
                directory_identity(path, private=True)
            except FileNotFoundError:
                continue
            shutil.rmtree(path)
        yield state
    finally:
        os.close(fd)


def retire_record(state):
    retired = state / "retired"
    (state / "active").rename(retired)
    shutil.rmtree(retired)


def retire(lock, state, snapshot):
    if read_lock(lock, state) != snapshot:
        raise Refusal("measurement link or record was replaced before retirement")
    try:
        # Even an empty directory from a legacy mkdir cannot be unlinked.
        lock.unlink()
    except (FileNotFoundError, IsADirectoryError) as error:
        raise Refusal("measurement link was removed or replaced before unlink") from error
    try:
        retire_record(state)
    except (OSError, ValueError) as error:
        raise RetirementCleanupError(str(error)) from error


def reserve(lock, record, command):
    with transitions(lock) as state:
        check_launcher(record)
        published = read_lock(lock, state)
        active = state / "active"
        # A stop on either side of publication can leave a complete record
        # without its link. Verify its scope before discarding it as well.
        reservation = published.reservation if published else read_reservation(active)
        if reservation is not None:
            old = reservation.record
            operation = "inspect cgroup"
            released = False
            try:
                evidence = drained(old)
                operation = "check owner exit"
                owner_exited(old)
                operation = "retire reservation"
                if published:
                    retire(lock, state, published)
                else:
                    if read_reservation(active) != reservation:
                        raise Refusal("detached measurement record was replaced")
                    operation = "clean detached reservation"
                    released = True
                    retire_record(state)
            except (Refusal, OSError, ValueError) as error:
                log_retirement_failure(lock, old, operation, error, released=released)
                raise
            log("recovered", lock, old, evidence=evidence, claimant=record["id"],
                claimant_run=record["run"], claimant_runner=record["runner"])
        pending = state / "pending"
        pending.mkdir(0o700)
        record["lock_identity"] = directory_identity(pending)
        pid_text = f"{record['pid']}\n"
        command_text = f"measurement {record['phase']}: {shlex.join(command)}\n"
        marker = json.dumps(record, sort_keys=True) + "\n"
        (pending / "pid").write_text(pid_text)
        (pending / "command").write_text(command_text)
        (pending / RECORD).write_text(marker)
        pending.rename(active)
        check_launcher(record)
        try:
            # A symlink and a legacy mkdir compete for the same pathname.
            lock.symlink_to(lock_target(state))
        except FileExistsError as error:
            # Publication lost, so no phase can use this record.
            expected = Snapshot(record["lock_identity"], (marker, pid_text, command_text), record)
            if read_reservation(active) != expected:
                raise Refusal("unpublished measurement record was replaced") from error
            retire_record(state)
            raise Refusal(f"another check acquired {lock}") from error
        log("acquired", lock, record)


def run_inside(lock, token, owner, owner_start, phase, command):
    env_fields = {"run": "GITHUB_RUN_ID", "attempt": "GITHUB_RUN_ATTEMPT", "job": "GITHUB_JOB",
                  "revision": "COMMIT", "runner": "RUNNER_NAME"}
    record = {field: os.environ.get(key) or "local" for field, key in env_fields.items()}
    record.update(id=token, version=1, phase=phase, uid=os.getuid(), pid=owner, start=owner_start,
                  host=host_identity(), scope=own_scope(token))
    reserve(lock, record, command)
    check_launcher(record)
    env = os.environ.copy()
    env["WHITEFOOT_CHECK_LOCK_DIR"] = str(lock / "check")
    for key in ("WHITEFOOT_CHECK_OWNER", "WHITEFOOT_CHECK_PGID", "WHITEFOOT_CHECK_STAGE_GROUP"):
        env.pop(key, None)
    os.execvpe(command[0], command, env)


def launch(token, owner, owner_start, phase, command):
    env = os.environ.copy()
    scope = ["systemd-run", "--user", "--scope", "--quiet", "--collect", "--property=Delegate=no",
             f"--unit={scope_name(token)}", "--"]
    if "XDG_RUNTIME_DIR" not in env:
        env["XDG_RUNTIME_DIR"] = f"/run/user/{os.getuid()}"
        scope.extend(["env", "-u", "XDG_RUNTIME_DIR"])
    return subprocess.run([*scope, sys.executable, "-I", str(Path(__file__).resolve()),
                           "inside", token, str(owner), owner_start, phase, *command], env=env).returncode


def run(lock, mode, phase, command):
    # Diagnose a legacy or damaged lock even on a host without a user manager.
    read_lock(lock, state_directory(lock))
    token = uuid.uuid4().hex
    owner = os.getpid()
    _, owner_start = process_identity(owner)
    status = launch(token, owner, owner_start, phase, command)
    exit_status = 128 - status if status < 0 else status
    try:
        snapshot = read_lock(lock, state_directory(lock))
    except (Refusal, OSError, ValueError) as error:
        log("release refused", lock, id=token, phase=phase, operation="read reservation", reason=str(error))
        return exit_status or (0 if mode == "cleanup" else BUSY)
    if snapshot is None or snapshot.reservation.record["id"] != token:
        raise Refusal(f"scope setup or reservation failed for {phase} (exit {status})")
    record = snapshot.reservation.record
    operation = "enter transition"
    released = False
    try:
        with transitions(lock) as state:
            operation = "inspect cgroup"
            evidence = drained(record)
            operation = "retire reservation"
            retire(lock, state, snapshot)
            released = True
            operation = "leave transition"
    except (Refusal, OSError, ValueError) as error:
        log_retirement_failure(lock, record, operation, error, released=released)
        if status == 0 and mode != "cleanup" and not isinstance(error, TransitionBusy):
            return BUSY
    else:
        log("released", lock, record, evidence=evidence)
    return exit_status


def main(args):
    lock = Path(os.environ.get("WHITEFOOT_CHECK_LOCK_DIR", f"/tmp/whitefoot-check-{os.getuid()}.lock"))
    if not lock.is_absolute() or len(args) < 3:
        print("usage: measure-lock.py {run|cleanup} PHASE COMMAND [ARG ...]", file=sys.stderr)
        return 2
    mode, *rest = args
    try:
        if mode == "inside" and len(rest) >= 5 and TOKEN.fullmatch(rest[0]):
            token, owner, owner_start, phase, *command = rest
            run_inside(lock, token, int(owner), owner_start, phase, command)
        elif mode in ("run", "cleanup"):
            phase, *command = rest
            return run(lock, mode, phase, command)
        else:
            return 2
    except (Refusal, OSError, ValueError) as error:
        log("deferred cleanup" if mode == "cleanup" else "refused", lock, reason=str(error))
        return 0 if mode == "cleanup" else BUSY


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
