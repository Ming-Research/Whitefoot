"""Seconds and rebuild counts of each Lean module in recent proof.yml runs.

Reads the job logs through `gh api` (GH_TOKEN, GITHUB_REPOSITORY) and writes
`modules.tsv` and `runs.tsv` in the directory given. Usage:
collect.py OUT [RUNS]
"""
import collections, json, os, re, statistics, subprocess, sys

repo = os.environ["GITHUB_REPOSITORY"]
out, want = sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 60
line = re.compile(r"Built (\S+?)(:[\w.]+)? \((\d+(?:\.\d+)?)(ms|s|m)\)")
scale = {"ms": 0.001, "s": 1, "m": 60}

failures, seen = 0, collections.Counter()

def api(path, raw=False):
    r = subprocess.run(["gh", "api", *(["--allow-escape-sequences"] if raw else []), path], capture_output=True)
    if r.returncode:
        global failures
        failures += 1
        if failures <= 8:
            print("gh api", path, r.returncode, r.stderr.decode("utf-8", "replace")[:300], file=sys.stderr)
        return None
    return r.stdout.decode("utf-8", "replace") if raw else json.loads(r.stdout)

runs, page = [], 1
while len(runs) < want and page <= 10:
    got = api(f"repos/{repo}/actions/workflows/proof.yml/runs?per_page=100&page={page}&status=completed")
    if got is None:
        sys.exit("cannot list the runs")
    if not got["workflow_runs"]:
        break
    for run in got["workflow_runs"]:
        if len(runs) >= want:
            break
        jobs = api(f"repos/{repo}/actions/runs/{run['id']}/jobs?per_page=50")
        job = next((j for j in (jobs or {}).get("jobs", [])
                    if j["name"] == "Lean model and proofs" and j["conclusion"] in ("success", "failure")), None)
        seen["listed"] += 1
        for j in (jobs or {}).get("jobs", []):
            seen[(j["name"], j["conclusion"])] += 1
        if job is None:
            continue
        log = api(f"repos/{repo}/actions/jobs/{job['id']}/logs", raw=True)
        if log is None:
            continue
        built = {}
        for m in line.finditer(log):
            if m[2] is None:
                built[m[1]] = float(m[3]) * scale[m[4]]
        estimate = re.search(r"estimated rebuild (\d+) s of (\d+) s", log)
        stage = re.search(r"(proof-build[\w-]*)\D{0,40}?(\d+(?:\.\d+)?) ?s\b", log)
        cpu = re.search(r"model name\s*:\s*(.*)", log)
        runs.append((run["id"], run["created_at"], run["event"], job["conclusion"], built,
                     estimate.groups() if estimate else ("-", "-"),
                     cpu[1].strip() if cpu else "-"))
    page += 1

seconds = collections.defaultdict(list)
for r in runs:
    for name, s in r[4].items():
        seconds[name].append(s)
print("seen", seen.most_common(12), "failures", failures, file=sys.stderr)
os.makedirs(out, exist_ok=True)
with open(f"{out}/runs.tsv", "w") as f:
    f.write("run\tcreated\tevent\tconclusion\tbuilt\tmodule_seconds\testimate\twhole\tcpu\n")
    for r in runs:
        f.write(f"{r[0]}\t{r[1]}\t{r[2]}\t{r[3]}\t{len(r[4])}\t{sum(r[4].values()):.0f}\t{r[5][0]}\t{r[5][1]}\t{r[6]}\n")
with open(f"{out}/modules.tsv", "w") as f:
    f.write("module\trebuilds\tmedian_s\tmax_s\ttotal_s\n")
    for name, s in sorted(seconds.items(), key=lambda kv: -sum(kv[1])):
        f.write(f"{name}\t{len(s)}\t{statistics.median(s):.1f}\t{max(s):.1f}\t{sum(s):.0f}\n")
