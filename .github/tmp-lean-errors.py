"""Build Lean modules and print every error, past a module that fails: a
declaration with an error is printed and then stands by `sorry` for the
modules after it. Temporary, for work on #1895; removed before the merge."""
import re, subprocess, sys

targets = sys.argv[1:]
seen, patched = set(), set()
START = re.compile(r"^(@\[.*\]\s*)?((private|protected|noncomputable|omit .* in|include .* in)\s+)*(theorem|lemma|def|instance|structure|inductive|abbrev|example|class)\b")


def body(text):
    depth = 0
    i = 0
    while i < len(text):
        c = text[i]
        if c in "([{⟨":
            depth += 1
        elif c in ")]}⟩":
            depth -= 1
        elif depth == 0 and text.startswith(":=", i):
            return i
        elif depth == 0 and text.startswith("\n  | ", i):
            return i
        i += 1
    return -1


def replace(path, line):
    lines = open(path).read().split("\n")
    k = min(line, len(lines)) - 1
    while k >= 0 and not START.match(lines[k]):
        k -= 1
    if k < 0 or (path, k) in patched:
        return None
    end = k + 1
    while end < len(lines) and not (lines[end] and not lines[end][0].isspace() and lines[end][0] not in "|)⟩}"):
        end += 1
    text = "\n".join(lines[k:end])
    if not re.search(r"\b(theorem|lemma)\b", lines[k]):
        return None
    at = body(text)
    if at < 0:
        return None
    patched.add((path, k))
    new = text[:at] + ":= by sorry" + "\n" * text[at:].count("\n")
    lines[k:end] = new.split("\n")
    open(path, "w").write("\n".join(lines))
    return lines[k][:90]


for turn in range(14):
    run = subprocess.run(["lake", "build", *targets], capture_output=True, text=True)
    out = run.stdout + run.stderr
    blocks = re.split(r"\n(?=error: |warning: |info: |trace: |[✖✔⚠ℹ] )", out)
    todo = []
    for b in blocks:
        m = re.match(r"error: (\S+\.lean):(\d+):(\d+): ", b)
        if m:
            todo.append((m[1], int(m[2])))
            if b not in seen:
                seen.add(b)
                print("@@", b[:3500], flush=True)
        elif b.startswith("info: ") and "Probe" in b:
            print("@@", b[:6000], flush=True)
    print(f"@@@ turn {turn}: exit {run.returncode}, {len(todo)} errors", flush=True)
    if run.returncode == 0:
        break
    if not todo:
        print(out[-6000:])
        break
    moved = [replace(p, n) for p, n in sorted(set(todo), reverse=True)]
    moved = [m for m in moved if m]
    print("@@@ stand by sorry:", *moved, sep="\n   ", flush=True)
    if not moved:
        break
sys.exit(1 if seen else 0)
