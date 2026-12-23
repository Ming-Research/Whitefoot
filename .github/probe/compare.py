"""Temporary (#1765): the compiler before and after over the same programs."""
import collections, concurrent.futures, glob, os, re, subprocess, sys, time
old, new, repo, work = map(os.path.abspath, sys.argv[1:5])
jobs = []  # (kind, label, directory, arguments)
def text_job(kind, label, text):
    at = f"{work}/{kind}/{re.sub(r'[^A-Za-z0-9_-]', '_', label)}"
    os.makedirs(at, exist_ok=True)
    open(f"{at}/program.wf", "w").write(text)
    jobs.append((kind, label, at, ["program.wf"]))
for path in sorted(glob.glob(f"{repo}/tests/**/*.wf", recursive=True) + glob.glob(f"{repo}/lib/**/*.wf", recursive=True) + glob.glob(repo + "/rese" + "arch/**/*.wf", recursive=True)):
    name = os.path.relpath(path, repo)
    kind = "conformance" if name.startswith("tests/conformance") else name.split("/")[0] + "-files"
    jobs.append((kind, name, repo, [name]))
for path in sorted(glob.glob(f"{repo}/**/modules.wfg", recursive=True)):
    jobs.append(("modules", os.path.relpath(path, repo), repo, ["--graph", os.path.relpath(path, repo), "--check-modules"]))
groups = collections.defaultdict(list)
for path in glob.glob(f"{repo}/tests/programs/**/*.wf", recursive=True):
    groups[os.path.dirname(path)].append(os.path.relpath(path, repo))
for directory, names in groups.items():
    if 1 < len(names) < 12: jobs.append(("program-directories", os.path.relpath(directory, repo), repo, sorted(names)))
for path in sorted(glob.glob(f"{repo}/docs/guide/*.md") + glob.glob(f"{repo}/docs/manual/*.md") + glob.glob(f"{repo}/README*.md")):
    for i, m in enumerate(re.finditer(r"^```whitefoot[^\n]*\n(.*?)^```", open(path).read(), re.M | re.S)):
        text_job("documents", f"{os.path.basename(path)}-{i}", m[1])
literal = re.compile(r'b?r(#+)"(.*?)"\1|b?"((?:[^"\\]|\\.)*)"', re.S)
escapes = {"n": "\n", "t": "\t", '"': '"', "\\": "\\", "0": "\0", "r": "\r", "'": "'"}
seen = set()
for path in sorted(glob.glob(f"{repo}/compiler/**/*.rs", recursive=True)):
    if "/target/" in path: continue
    for i, m in enumerate(literal.finditer(open(path).read())):
        text = m[2] if m[1] else re.sub(r"\\(\n\s*|.)", lambda e: escapes.get(e[1], ""), m[3], flags=re.S)
        if re.search(r"^(fn|struct|enum|alias) ", text, re.M) and "{\n" in text and text not in seen:
            seen.add(text)
            text_job("compiler-tests", f"{os.path.relpath(path, repo)}-{i}", text)
for path in sorted(glob.glob(f"{work}/generated/*.wf")):
    jobs.append(("generated", os.path.basename(path), f"{work}/generated", [os.path.basename(path)]))
for path in sorted(glob.glob(f"{work}/pairs/*.wf")):
    jobs.append(("pairs", os.path.basename(path), f"{work}/pairs", [os.path.basename(path)]))

def run(binary, job, defect=False):
    env = {**os.environ, "WF_PROBE": "1", **({"WF_DEFECT": "1"} if defect else {})}
    try:
        done = subprocess.run([binary, "--check", *job[3]] if "--check-modules" not in job[3] else [binary, *job[3]], cwd=job[2], env=env, capture_output=True, timeout=100)
    except subprocess.TimeoutExpired:
        return "timeout", "", []
    said = done.stderr.decode(errors="replace").split("\n")
    probes = sorted(line for line in said if line.startswith("@probe "))
    return done.returncode, done.stdout.decode(errors="replace") + "\n".join(line for line in said if not line.startswith("@probe ")), probes
def plain(lines):
    """The probes with ids that number an order of interning named by first appearance."""
    names = {}
    return [re.sub(r"\b(CapturedPlaceId|FormalOffsetId)\((\d+)\)", lambda m: names.setdefault((m[1], m[2]), f"{m[1]}#{len(names)}"), line) for line in lines]
def rule(outcome):
    m = re.search(r"error\[([A-Z]+-\d+)\]", outcome[1]) or re.search(r"\[([A-Z]+-\d+)\]", outcome[1])
    return f"exit {outcome[0]}" + (f" {m[1]}" if m else "")
def one(job):
    before, after = run(old, job), run(new, job)
    defect = run(new, job, True) if job[0] in ("generated", "pairs") else None
    return job, before, after, defect
count, rules, shown = collections.Counter(), collections.Counter(), 0
began = time.time()
with concurrent.futures.ThreadPoolExecutor(os.cpu_count()) as pool:
    for job, before, after, defect in pool.map(one, jobs):
        kind = job[0]
        count[kind, "programs"] += 1
        count[kind, "questions"] += sum(line.count("CheckedCallSeparation {") for line in before[2])
        count[kind, "analyzed functions"] += len(before[2]) // 2
        if before[0] not in (0, 1): count[kind, f"exit {before[0]}"] += 1
        family = job[1].split("-")[0] if kind == "generated" else kind
        rules[family, rule(before)] += 1
        for phrase in ("rewrites it before the call", "rewrites it before the access", "UnestablishedPayloadVariant"):
            if phrase in before[1]: count[kind, phrase] += 1
        if "captured window bound" in before[1]: count[kind, "window bound unproved"] += 1
        same_text, same_probe = before[:2] == after[:2], before[2] == after[2]
        renamed = same_probe or plain(before[2]) == plain(after[2])
        if not same_text: count[kind, "DIFFERENT text"] += 1
        if not renamed: count[kind, "DIFFERENT questions or records"] += 1
        if renamed and not same_probe: count[kind, "same after renaming ids"] += 1
        if defect: count[kind, "defect: text differs"] += before[:2] != defect[:2]; count[kind, "defect: questions or records differ"] += plain(before[2]) != plain(defect[2])
        if (not same_text or not renamed) and (shown < 12 or not same_text):
            shown += 1
            print(f"==== {kind} {job[1]}: text {same_text} probes {renamed}")
            if not same_text: print("--- before", before[0], before[1][:1500], "\n--- after", after[0], after[1][:1500])
            else:
                for one_line, other in zip(plain(before[2]) + ["(end)"], plain(after[2]) + ["(end)"]):
                    if one_line != other:
                        at = next((i for i, (a, b) in enumerate(zip(one_line, other)) if a != b), min(len(one_line), len(other)))
                        print("--- before", len(one_line), one_line[:80], "...", one_line[max(0, at - 300):at + 400]); print("--- after", len(other), other[max(0, at - 300):at + 400]); break
        if kind == "pairs": print(f"==== pair {job[1]} exit {before[0]}\n{before[1]}")
print(f"{len(jobs)} programs in {time.time() - began:.0f} s")
for key, value in sorted(count.items()): print("count", *key, value, sep=" | ")
for key, value in sorted(rules.items()):
    if key[0] in ("ref2", "eff2", "eff5", "op10", "op11", "share2", "hold1", "payload", "rewrite") or value > 20: print("rule", *key, value, sep=" | ")
sys.exit(any(v for (k, what), v in count.items() if what.startswith("DIFFERENT")))
