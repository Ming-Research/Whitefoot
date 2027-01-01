"""Verify the entire check before reusing any part of it on a push to main.

Print the record URL for gate-scope.sh, or the action (skip or build) for a
named workflow. No output means check as usual. Only a lot with publication
disabled may use gate-scope.sh's old merge heuristic.
"""

from datetime import datetime
import io
import os
from pathlib import Path
import re
import subprocess
import sys
import tomllib
import zipfile

from lot_manifest import fields, manifest_with_digest, number, parse


NAME = "wf-agents check"


def api(path, *options, may_be_missing=False):
    repository = os.environ["GITHUB_REPOSITORY"]
    result = subprocess.run(
        ["gh", "api", "--method", "GET", f"repos/{repository}/{path}", *options],
        capture_output=True, check=False,
    )
    if result.returncode:
        error = result.stderr.decode(errors="replace").strip()
        if may_be_missing and re.search(r"\(HTTP (404|410)\)", error):
            raise ValueError(f"{path} is unavailable")
        raise OSError(f"{path}: {error}")
    return result.stdout


def list_api(path, key, *options, may_be_missing=False):
    pages = parse(api(path, "--paginate", "--slurp", *options, may_be_missing=may_be_missing))
    return [entry for page in pages for entry in page[key]]


def only(entries, description):
    if len(entries) != 1:
        raise ValueError(f"expected one {description}, found {len(entries)}")
    return entries[0]


def timestamp(value):
    if isinstance(value, str):
        date = datetime.fromisoformat(value)
        if date.utcoffset() is not None:
            return int(date.timestamp())
    raise ValueError("a batch check or push timestamp is missing or has no time zone")


def checked_run(entry, actor, tail, digest):
    named = fields(entry, "workflow", "run", "attempt")
    workflow, run, attempt = named.values()
    if not number(run) or not number(attempt):
        raise ValueError(f"invalid run or attempt for {workflow}")

    reading = parse(api(f"actions/runs/{run}/attempts/{attempt}", may_be_missing=True))
    if (
        reading.get("id") != run
        or reading.get("run_attempt") != attempt
        or reading.get("path") != f".github/workflows/{workflow}"
        or reading.get("event") != "workflow_dispatch"
        or (reading.get("actor") or {}).get("login") != actor
        or reading.get("conclusion") != "success"
    ):
        raise ValueError(f"{workflow} run {run} attempt {attempt} is not a matching successful dispatch")

    name = f"lot-check-{attempt}"
    artifacts = list_api(f"actions/runs/{run}/artifacts", "artifacts", "-f", f"name={name}", may_be_missing=True)
    artifact = only([item for item in artifacts if item.get("name") == name], f"{name} artifact for run {run}")
    if artifact.get("expired") is not False or not number(artifact.get("id")):
        raise ValueError(f"{name} artifact for run {run} is unavailable")
    download = api(f"actions/artifacts/{artifact['id']}/zip", may_be_missing=True)
    with zipfile.ZipFile(io.BytesIO(download)) as archive:
        info = only(archive.infolist(), "file in the batch artifact")
        if info.filename != "lot-check.json" or info.file_size > 4096:
            raise ValueError(f"invalid batch artifact for run {run} attempt {attempt}")
        receipt = parse(archive.read(info))
    expected = {"commit": tail, "sha256": digest, "workflow": workflow, "run": run, "attempt": attempt}
    if receipt != expected or not number(receipt["run"]) or not number(receipt["attempt"]):
        raise ValueError(f"batch artifact for run {run} attempt {attempt} differs from the record")


def checked_machine(entry):
    _, machine, call = fields(entry, "workflow", "machine", "call").values()
    trusted = os.environ.get("WHITEFOOT_PROOF_MACHINE", "")
    if not trusted.strip() or machine != trusted:
        raise ValueError("the build machine is missing or untrusted")
    if not isinstance(call, str) or not re.fullmatch(r"[0-9a-f]{32}", call):
        raise ValueError("invalid build machine call")


def adopted_check(full, call=None):
    app_id = os.environ.get("WHITEFOOT_AGENTS_APP_ID", "")
    if not re.fullmatch(r"[1-9][0-9]*", app_id):
        raise ValueError("the engine's GitHub App ID is unavailable")
    tail = os.environ["GITHUB_SHA"]
    runs = list_api(
        f"commits/{tail}/check-runs", "check_runs", "-f", f"check_name={NAME}",
        "-F", f"app_id={app_id}", "-f", "filter=all",
    )
    matches = [run for run in runs if (run.get("app") or {}).get("id") == int(app_id) and run.get("name") == NAME]
    found = only(matches, f"{NAME} record from the engine's GitHub App")
    if found.get("head_sha") != tail or found.get("status") != "completed" or found.get("conclusion") != "success":
        raise ValueError("the check record does not report success on the pushed commit")
    # The engine publishes then pushes, often in one GitHub timestamp second.
    # A tie cannot substitute another change: the App's record must still match
    # both ends of this push, the manifest digest and every workflow below.
    if call is None:
        event = parse(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
        pushed_at = event["repository"].get("pushed_at")
        if not number(pushed_at):
            pushed_at = timestamp(pushed_at)
        if timestamp(found.get("completed_at")) > pushed_at:
            raise ValueError("the check record completed after this push's timestamp second")
    slug = found["app"]["slug"]
    if not isinstance(slug, str) or not re.fullmatch(r"[a-zA-Z0-9-]+", slug) or not number(found.get("id")):
        raise ValueError("the check record lacks a GitHub App slug or check run ID")
    record = fields(parse(found["output"]["text"]), "version", "manifest", "sha256", "runs")
    version = record["version"]
    if type(version) is not int or version not in (1, 2):
        raise ValueError("unsupported check record version")
    digest = record["sha256"]
    manifest = manifest_with_digest(record["manifest"], digest)
    if manifest["tail"] != tail or (call is None and manifest["base"] != event["before"]):
        raise ValueError("the recorded batch does not match the push's base and head")
    workflows = full["workflows"]
    if not isinstance(record["runs"], list) or not workflows or [run["workflow"] for run in record["runs"]] != workflows:
        raise ValueError("the record does not name the declared full workflows in order")
    if len(set(workflows)) != len(workflows):
        raise ValueError("duplicate full workflow")
    # A lot's record is version 1, all hosted. A batch's is version 2: the
    # machine judges every workflow declared for it, and GitHub the others.
    whole = full.get("whole", {}).get("workflows", []) if version == 2 else []
    if version == 2 and not set(whole) & set(workflows):
        raise ValueError("version 2 needs a workflow declared for the machine")
    if call is not None and ("proof.yml" not in whole or "proof.yml" not in workflows):
        raise ValueError("no machine proof for this build")
    for run in record["runs"]:
        if run["workflow"] in whole:
            checked_machine(run)
            if call is not None and run["workflow"] == "proof.yml" and run["call"] != call:
                raise ValueError("the machine proof is for another call")
        else:
            checked_run(run, f"{slug}[bot]", tail, digest)
    server = os.environ.get("GITHUB_SERVER_URL", "https://github.com")
    return whole, f"{server}/{os.environ['GITHUB_REPOSITORY']}/runs/{found['id']}"


def main():
    declaration = Path(__file__).resolve().parent.parent / "wf-agents.toml"
    with declaration.open("rb") as config:
        project = tomllib.load(config)
    full = project.get("ci", {}).get("full", {})
    if sys.argv[1:] == ["--receive"]:
        try:
            adopted_check(full, os.environ["MACHINE_CALL"])
        except (KeyError, TypeError, AttributeError, ValueError, zipfile.BadZipFile, RuntimeError) as error:
            sys.exit(f"batch check record: {error}")
        return
    # Batches always publish. Only lots can opt into the old merge heuristic.
    if full.get("publish_runs") is not True and project.get("pull_request", {}).get("batches") is not True:
        print("disabled")
        return
    try:
        if len(sys.argv) == 1:
            workflow = Path(os.environ["GITHUB_WORKFLOW_REF"].split("@", 1)[0]).name
        else:
            workflow, = sys.argv[1:]
        if workflow not in full["workflows"]:
            raise ValueError(f"{workflow} was not checked")
        whole, url = adopted_check(full)
        if len(sys.argv) == 1:
            print(url)
        else:
            print(f"Verified batch check {url}", file=sys.stderr)
            print("build" if workflow == "proof.yml" and workflow not in whole else "skip")
    except (KeyError, TypeError, AttributeError, ValueError, zipfile.BadZipFile, RuntimeError) as error:
        print(f"batch check record: {error}", file=sys.stderr)


if __name__ == "__main__":
    try:
        main()
    except OSError as error:
        sys.exit(f"batch check record query failed: {error}")
