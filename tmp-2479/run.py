import glob, os, re, subprocess, sys, tempfile
NEW, BASE = sys.argv[1], sys.argv[2]
def run(wf, text):
    d = tempfile.mkdtemp()
    src = os.path.join(d, "p.wf")
    open(src, "w").write(text)
    p = subprocess.run([wf, "-o", os.path.join(d, "bin"), src], capture_output=True, text=True, timeout=600)
    out = (p.stdout + p.stderr).replace(d, "")
    return p.returncode, out.strip()[:1600]
for f in sorted(glob.glob("tmp-2479/diff/*.wf")):
    t = open(f).read()
    bc, b = run(BASE, t.replace("@", "^"))
    nc, n = run(NEW, t.replace("@", ""))
    def norm(s):
        s = re.sub(r"\b([rf])\^", r"\1", s)
        return re.sub(r"\d+(?=\.\.\d)|(?<=\.\.)\d+|:\d+:\d+", "N", s)
    print("=== DIFF", f, "base", bc, "new", nc, "SAME" if bc == nc and norm(b) == norm(n) else "DIFFERS")
    print("--- new\n" + n)
    if bc != nc or norm(b) != norm(n):
        print("--- base\n" + b)
for f in sorted(glob.glob("tmp-2479/new/*.wf")):
    t = open(f).read()
    print("=== NEW", f)
    for step in range(4):
        c, out = run(NEW, t)
        print("[step %d] exit %d\n%s" % (step, c, out))
        if c == 0:
            break
        m = re.search(r"mechanical_fix: (delete the `\^` and write|write) `([^`]*)`.*applies only to a reference", out)
        if not m:
            break
        x, done = m.group(2), False
        for i, ch in enumerate(t):
            if ch != "^" or done:
                continue
            rep = "" if m.group(1).startswith("delete") else ".inner"
            # the written place that the repair replaces: x with this `^` put back
            for s in range(max(0, i - len(x)), i + 1):
                head = t[s:i]
                if x.startswith(head + rep):
                    tail = x[len(head + rep):]
                    if t[i + 1 : i + 1 + len(tail)] == tail:
                        t = t[:s] + x + t[i + 1 + len(tail) :]
                        done = True
                        break
        if not done:
            print("REPAIR TEXT NOT A PLACE IN SOURCE:", x)
            break
