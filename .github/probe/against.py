"""Temporary (#1765): main's compiler and the changed one over every program of a directory."""
import collections, concurrent.futures, glob, os, re, subprocess, sys, time
old, new, work, seconds = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2]), sys.argv[3], int(sys.argv[4])
def run(binary, name, defect=False):
    env = {**os.environ, "WF_PROBE": "1", **({"WF_DEFECT": "1"} if defect else {})}
    began = time.time()
    try: done = subprocess.run([binary, "--check", name], cwd=work, env=env, capture_output=True, timeout=60)
    except subprocess.TimeoutExpired: return ("timeout", ""), [], 60
    said = done.stderr.decode(errors="replace").split("\n")
    probes = sorted(l for l in said if l.startswith("@probe "))
    return (done.returncode, done.stdout.decode(errors="replace") + "\n".join(l for l in said if not l.startswith("@probe "))), probes, time.time() - began
def plain(lines):
    names = {}
    return [re.sub(r"\b(CapturedPlaceId|FormalOffsetId)\((\d+)\)", lambda m: names.setdefault((m[1], m[2]), f"{m[1]}#{len(names)}"), l) for l in lines]
def rule(out):
    m = re.search(r"\[([A-Z]+-\d+)\]: (\w+)", out[1])
    return f"exit {out[0]}" + (f" {m[1]} {m[2]}" if m else "" if out[0] == 0 else " " + out[1].strip()[:90])
def one(at):
    i, name = at
    if time.time() > stop: return None
    return name, run(old, name), run(new, name), run(new, name, True) if i % 10 == 0 else None
stop, began = time.time() + seconds, time.time()
names = sorted((os.path.basename(p) for p in glob.glob(work + "/*.wf")), key=lambda n: n.rsplit("-", 1)[1].rjust(12))
count, rules, shown = collections.Counter(), collections.Counter(), collections.Counter()
with concurrent.futures.ThreadPoolExecutor(os.cpu_count()) as pool:
    for got in pool.map(one, enumerate(names)):
        if got is None: count["not run"] += 1; continue
        name, before, after, defect = got
        count["programs"] += 1
        family = name.split("--")[0] if name.split("--")[0] in ("cursor", "projected", "rows", "recursive", "states") else "mutants"
        rules[family, rule(before[0])] += 1
        count["questions"] += sum(l.count("CheckedCallSeparation {") for l in before[1])
        text, probes = before[0] != after[0], plain(before[1]) != plain(after[1])
        count["DIFFERENT text"] += text
        count["DIFFERENT questions or records"] += probes
        if defect: count["defect tried"] += 1; count["defect told apart"] += before[0] != defect[0] or plain(before[1]) != plain(defect[1])
        if after[2] > 3 * before[2] + 1: print("SLOWER", name, before[2], after[2])
        kind = (text, rule(before[0])[:40], rule(after[0])[:40])
        if text or probes:
            shown[kind] += 1
            if shown[kind] <= 3:
                print(f"==== {name}: text {text} probes {probes}\n{open(os.path.join(work, name)).read()}")
                print("--- before", before[0][0], before[0][1][:1200], "\n--- after", after[0][0], after[0][1][:1200])
                for a, b in zip(plain(before[1]) + ["(end)"], plain(after[1]) + ["(end)"]):
                    if a != b:
                        i = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
                        print("--- before", len(a), a[:60], "...", a[max(0, i - 200):i + 300], "\n--- after", len(b), b[max(0, i - 200):i + 300]); break
print(f"{time.time() - began:.0f} s")
for key, value in sorted(count.items()): print("count |", key, "|", value)
for key, value in sorted(rules.items(), key=lambda kv: (kv[0][0], -kv[1])):
    if value > (0 if key[0] != "mutants" else 15): print("rule |", *key, "|", value)
sys.exit(bool(count["DIFFERENT text"] or count["DIFFERENT questions or records"]))
