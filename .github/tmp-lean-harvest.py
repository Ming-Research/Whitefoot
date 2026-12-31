"""Collect every Lean error of a set of modules in one run (work W2301).

A module that fails stops its dependents, so one build shows only the first
layer. Here a failing proof is reported and then left out on the runner, with
the line numbers kept, and the build goes on. Nothing this builds is evidence.
"""
import re, subprocess, sys, time

START = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|public|local|scoped|unsafe|partial)\s+)*"
                   r"(theorem|lemma|def|structure|inductive|instance|example|abbrev|class|opaque|#\w+|end|section|"
                   r"namespace|variable|open|mutual|set_option|attribute|deriving|import|module|universe|/--|/-!|/-|--)")
OPEN, CLOSE = "([{⟨", ")]}⟩"
limit = time.time() + float(sys.argv[1])
targets = sys.argv[2:]
seen, given_up, told = set(), set(), set()


def show(block):
    kind, path, line, col, text = block
    key = (path, line, col, text[0])
    if key in told or "declaration uses" in text[0]:
        return
    told.add(key)
    print(f"{kind}: {path}:{line}:{col}: " + "\n".join(text[:70])[:5000], flush=True)


def build():
    """Errors are printed as they come: a runner that is stopped keeps them."""
    lake = subprocess.Popen(["lake", "build", *targets], stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            text=True, errors="replace")
    blocks, now = [], None
    for line in lake.stdout:
        line = line.rstrip("\n")
        head = re.match(r"^(error|warning): (\S+\.lean):(\d+):(\d+): (.*)", line)
        if head or re.match(r"^(error|warning|info|trace|Some required|Build completed|[✔✖ℹ⚠])", line):
            if now:
                show(now)
            now = [head[1], head[2], int(head[3]), int(head[4]), [head[5]]] if head else None
            if now:
                blocks.append(now)
        elif now:
            now[4].append(line)
    if now:
        show(now)
    return lake.wait(), blocks


def body_at(lines, first, last):
    """The line and column where the proof of the declaration begins."""
    depth = 0
    for i in range(first, last):
        line = lines[i]
        if i > first and depth == 0 and re.match(r"^\s+\| ", line):
            return i, 0
        k = 0
        while k < len(line):
            c = line[k]
            if line.startswith("--", k):
                break
            if c in OPEN:
                depth += 1
            elif c in CLOSE:
                depth -= 1
            elif depth == 0 and line.startswith(":=", k) and not re.search(r"\b(let|have)\s[^;]*$", line[:k]):
                return i, k
            k += 1
    return None


def leave_out(path, at):
    lines = open(path).read().split("\n")
    first = min(at, len(lines)) - 1
    while first > 0 and not (lines[first] and START.match(lines[first])):
        first -= 1
    last = first + 1
    while last < len(lines) and not (lines[last] and not lines[last][0].isspace() and START.match(lines[last])):
        last += 1
    kind = START.match(lines[first])
    if not kind:
        return False
    if kind[1].startswith("#") or kind[1] == "example":
        for i in range(first, last):
            lines[i] = ""
    elif kind[1] in ("theorem", "lemma"):
        where = body_at(lines, first, last)
        if where is None or (path, first) in seen:
            return False
        seen.add((path, first))
        i, k = where
        lines[i] = lines[i][:k] + (" := sorry" if k == 0 else ":= sorry")
        for j in range(i + 1, last):
            lines[j] = ""
    else:
        return False
    open(path, "w").write("\n".join(lines))
    return True


for turn in range(1, 60):
    began = time.time()
    code, blocks = build()
    errors = [b for b in blocks if b[0] == "error"]
    print(f"== turn {turn}: exit {code}, {len(errors)} errors, {time.time() - began:.0f} s ==", flush=True)
    changed = False
    done = set()
    # From the end of each file, so that an earlier range is unchanged.
    for _, path, line, _, _ in sorted(errors, key=lambda b: (b[1], -b[2])):
        if (path, line) in done:
            continue
        done.add((path, line))
        if leave_out(path, line):
            changed = True
        elif (path, line) not in given_up:
            given_up.add((path, line))
            print(f"-- {path}:{line} is no proof that can be left out", flush=True)
    if code == 0 or not changed or time.time() > limit:
        break
print(f"== {len(seen)} proofs left out, {len(given_up)} places not ==")
