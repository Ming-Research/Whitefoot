import re, sys
log = open(sys.argv[1]).read()
src = {"TmpDerived": open(sys.argv[2]).read().split("\n"), "TmpProblems": open(sys.argv[3]).read().split("\n"), "TmpRefs": open(sys.argv[4]).read().split("\n")}
got = {(m[0], int(m[1])): m[2] for m in re.findall(r"G (\w+) (\d+) (true|false)", log)}
for name, lines in src.items():
    sec = ""
    for i, l in enumerate(lines, 1):
        if l.startswith("namespace "): sec = l[10:]
        if name == "TmpProblems" and sec == "Rebound": break
        if l.startswith("#guard "):
            v = got.get((name, i), "no value")
            print(f"{'passes' if v == 'true' else 'FAILS ' if v == 'false' else v} | {sec} | {l[7:]}")
