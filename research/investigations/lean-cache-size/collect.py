#!/usr/bin/env python3
"""Reads the logs of Lean check runs and prints, for each, what it restored,
what it rebuilt and whether it kept its build. usage: collect.py FROM..TO REPO"""
import json, re, subprocess, sys

REPO = sys.argv[2]


def api(path):
    extra = ["--allow-escape-sequences"] if path.endswith("/logs") else []
    return subprocess.run(["gh", "api", *extra, f"repos/{REPO}/{path}"], check=True,
                          capture_output=True).stdout.decode("utf-8", "replace")


def one(pattern, text, default="-"):
    found = re.search(pattern, text)
    return found.group(1) if found else default


def runs(workflow):
    for page in range(1, 11):
        got = json.loads(api(f"actions/workflows/{workflow}/runs?created={sys.argv[1]}&per_page=100&page={page}"))
        yield from got["workflow_runs"]
        if len(got["workflow_runs"]) < 100:
            break


print("run\tkind\tcommit\tstarted\tcompleted\trestored\tkept\twhy_not\trebuild\ttotal\tclass\tbuild_s\tunfinished\tbytes\tbest_listed")
found_runs = [("f", r["id"]) for r in runs("fast.yml")] + [("m", r["id"]) for r in runs("proof.yml")]
for kind, run in found_runs:
    name = "proof" if kind == "f" else "Lean model and proofs"
    try:
        jobs = json.loads(api(f"actions/runs/{run}/jobs?filter=latest&per_page=100"))["jobs"]
        job = next((j for j in jobs if j["name"] == name), None)
        if job is None or job["conclusion"] in (None, "skipped"):
            continue
        log = api(f"actions/jobs/{job['id']}/logs")
    except subprocess.CalledProcessError as error:
        print(f"{run}\t{kind}\tunread {error.stderr[:80]!r}")
        continue
    # A step's script is echoed before its output; read output lines only.
    log = "\n".join(line[29:] for line in log.splitlines() if "\x1b[36;1m" not in line)
    print("\t".join([
        str(run), kind, one(r"git log -1 --format=%H\n'?([0-9a-f]{40})", log), job["started_at"] or "-", job["completed_at"] or "-",
        one(r"(?m)^Restored (\S+)$", log),
        one(r"(?m)^The build directory is kept as (\S+)\.$", log),
        one(r"(?m)^The build directory is not kept: (.*)\.$", log),
        one(r"proof-check: (\d+) of \d+ modules to rebuild", log),
        one(r"proof-check: \d+ of (\d+) modules to rebuild", log),
        one(r'(?m)^(cold|narrow|wide)$', log),
        one(r"== END proof-build\S*: ([0-9.]+) ?s", log),
        one(r"did not finish (\d+) modules", log),
        one(r"Cache Size: ~\d+ MB \((\d+) B\)", log),
        one(r"(?m)^((?:proof-lake-v2|fast-proof-v3)\S+ of [0-9a-f]{12}: .* of work)$", log),
    ]), flush=True)
