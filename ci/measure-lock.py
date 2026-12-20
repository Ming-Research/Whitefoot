#!/usr/bin/env python3
"""Reserve the check lock while a measurement phase uses shared files.

The legacy lock name excludes ordinary checks, including older revisions.
The transition lock serializes changes to that name by measurement guards.
Only the kernel cgroup records whether the phase can still have writers.
"""

from contextlib import contextmanager
import ctypes
from dataclasses import dataclass
import errno
import fcntl
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import stat
import subprocess
import sys
import uuid


CGROUP = Path("/sys/fs/cgroup")
RECORD = "measurement.json"
BUSY = 75
TOKEN = re.compile(r"[0-9a-f]{32}\Z")
HOST_FIELDS = ("boot", "pid_namespace", "mount_namespace", "cgroup_namespace", "hierarchy")
JOB_FIELDS = ("run", "attempt", "job", "revision", "runner", "phase")


class Refusal(Exception):
    """The evidence does not authorize changing the shared files."""


class TransitionBusy(Refusal):
    """A different claimant is inspecting or updating the lock name."""


def file_identity(info):
    return f"{info.st_dev}:{info.st_ino}"


def directory_identity(path, private=False):
    info = path.lstat()
    if not stat.S_ISDIR(info.st_mode):
        raise Refusal(f"{path} is not a directory")
    if private and (info.st_uid != os.getuid() or stat.S_IMODE(info.st_mode) != 0o700):
        raise Refusal(f"{path} is not a private directory of this user")
    return file_identity(info)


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


def populated(path):
    rows = (path / "cgroup.events").read_text().splitlines()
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
    identity = directory_identity(path)
    if not populated(path) or identity != directory_identity(path):
        raise Refusal("cannot verify the identity of the phase's live cgroup")
    return {"path": paths[0], "identity": identity, "parent": directory_identity(path.parent)}


def drained(record):
    if record["host"] != host_identity() or record["uid"] != os.getuid():
        raise Refusal("recorded host, namespace or user identity differs")
    scope = record["scope"]
    path = scope_path(scope_name(record["id"]), scope["path"])
    if directory_identity(path.parent) != scope["parent"]:
        raise Refusal("recorded cgroup parent was replaced")
    try:
        identity = directory_identity(path)
        if identity != scope["identity"]:
            raise Refusal("recorded cgroup was replaced")
        if populated(path):
            raise Refusal("recorded scope still has live processes")
        if directory_identity(path) != identity:
            raise Refusal("recorded cgroup changed during inspection")
    except FileNotFoundError:
        try:
            path.lstat()
        except FileNotFoundError:
            if directory_identity(path.parent) == scope["parent"]:
                return "recorded cgroup removed from its verified parent"
        raise Refusal("recorded cgroup changed or became unreadable during inspection")
    return "recorded cgroup reports populated 0"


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


def read_record_file(directory, name):
    fd = os.open(name, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=directory)
    with os.fdopen(fd) as file:
        info = os.fstat(file.fileno())
        if not stat.S_ISREG(info.st_mode) or info.st_uid != os.getuid() or not info.st_mode & stat.S_IRUSR:
            raise Refusal(f"{name} is not a readable reservation file of this user")
        return file.read()


def read_reservation(lock):
    try:
        identity = directory_identity(lock, private=True)
    except FileNotFoundError:
        return None
    directory = os.open(lock, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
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
    if directory_identity(lock, private=True) != identity:
        raise Refusal("lock directory was replaced during inspection")
    return Snapshot(identity, (marker, pid, command), record)


def log(event, lock, record=None, **details):
    if record is not None:
        details.update({field: record[field] for field in ("id", "pid", "start", *JOB_FIELDS)})
        details["scope"] = record["scope"]
    print(f"measure-lock: {event} {lock} {json.dumps(details, sort_keys=True)}", file=sys.stderr, flush=True)


def move_to_vacant(source, target):
    # POSIX rename can replace a legacy check's empty, just-created directory.
    # Linux RENAME_NOREPLACE makes that mkdir and publication one arbitration.
    try:
        rename = ctypes.CDLL(None, use_errno=True).renameat2
    except AttributeError as error:
        raise Refusal("atomic no-replace publication is unavailable") from error
    rename.argtypes = (ctypes.c_int, ctypes.c_char_p, ctypes.c_int, ctypes.c_char_p, ctypes.c_uint)
    rename.restype = ctypes.c_int
    at_fdcwd, rename_noreplace = -100, 1
    if rename(at_fdcwd, os.fsencode(source), at_fdcwd, os.fsencode(target), rename_noreplace):
        code = ctypes.get_errno()
        if code == errno.EEXIST:
            raise Refusal(f"another check acquired {target}")
        raise OSError(code, os.strerror(code), target)


@contextmanager
def transitions(lock):
    state = lock.with_name(lock.name + ".measure")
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
        pending = state / "pending"
        try:
            directory_identity(pending, private=True)
        except FileNotFoundError:
            pass
        else:
            shutil.rmtree(pending)
        for retired in state.glob("retired-*"):
            remove_retired(lock, retired)
        yield state
    finally:
        os.close(fd)


def remove_retired(lock, retired):
    identity = retired.name.removeprefix("retired-")
    if directory_identity(retired, private=True) != identity:
        # A removal outside the transition lock may have raced with rename.
        # Keep the other owner's directory even if the name is now occupied.
        try:
            move_to_vacant(retired, lock)
        except (Refusal, OSError) as error:
            raise Refusal(f"replacement lock preserved at {retired}: {error}") from error
        raise Refusal("a replacement lock was restored without deletion")
    shutil.rmtree(retired)


def retire(lock, state, snapshot):
    if read_reservation(lock) != snapshot:
        raise Refusal("lock directory or record was replaced before retirement")
    retired = state / f"retired-{snapshot.identity}"
    move_to_vacant(lock, retired)
    remove_retired(lock, retired)


def reserve(lock, record, command):
    with transitions(lock) as state:
        check_launcher(record)
        snapshot = read_reservation(lock)
        if snapshot is not None:
            old = snapshot.record
            try:
                evidence = drained(old)
                owner_exited(old)
                retire(lock, state, snapshot)
            except (Refusal, OSError, ValueError) as error:
                log("retained", lock, old, reason=str(error))
                raise
            log("recovered", lock, old, evidence=evidence, claimant=record["id"],
                claimant_run=record["run"], claimant_runner=record["runner"])
        pending = state / "pending"
        pending.mkdir(0o700)
        record["lock_identity"] = directory_identity(pending)
        (pending / "pid").write_text(f"{record['pid']}\n")
        (pending / "command").write_text(f"measurement {record['phase']}: {shlex.join(command)}\n")
        (pending / RECORD).write_text(json.dumps(record, sort_keys=True) + "\n")
        check_launcher(record)
        move_to_vacant(pending, lock)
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
    read_reservation(lock)
    token = uuid.uuid4().hex
    owner = os.getpid()
    _, owner_start = process_identity(owner)
    status = launch(token, owner, owner_start, phase, command)
    snapshot = read_reservation(lock)
    if snapshot is None or snapshot.record["id"] != token:
        raise Refusal(f"scope setup or reservation failed for {phase} (exit {status})")
    try:
        with transitions(lock) as state:
            evidence = drained(snapshot.record)
            retire(lock, state, snapshot)
            log("released", lock, snapshot.record, evidence=evidence)
    except (Refusal, OSError, ValueError) as error:
        log("retained", lock, snapshot.record, reason=str(error))
        if status == 0 and mode != "cleanup" and not isinstance(error, TransitionBusy):
            return BUSY
    return 128 - status if status < 0 else status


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
