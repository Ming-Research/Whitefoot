import re, sys
log = open(sys.argv[1]).read()
src = {"TmpDerived": open(sys.argv[2]).read().split("\n"), "TmpTesting": open(sys.argv[3]).read().split("\n")}
got = {(m[0], int(m[1])): m[2] for m in re.findall(r"G (\w+) (\d+) (true|false)", log)}
for name, lines in src.items():
    sec = ""
    for i, l in enumerate(lines, 1):
        if l.startswith("namespace "): sec = l[10:]
        if l.startswith("#guard "):
            v = got.get((name, i), "no value")
            if name == "TmpTesting" or v == "no value":
                print(f"{'passes' if v == 'true' else 'FAILS ' if v == 'false' else v} | {i} {sec} | {l[7:]}")
