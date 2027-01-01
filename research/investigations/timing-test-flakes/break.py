"""break.py FAULT: breaks the runtime of a throwaway checkout with one of the
faults of judge.py."""
import ast, sys

source = open("research/investigations/timing-test-flakes/judge.py").read()
names = {}
for node in ast.parse(source).body:
    if isinstance(node, ast.Assign) and getattr(node.targets[0], "id", "") in ("WATCH", "FAULTS"):
        exec(compile(ast.Module([node], []), "judge.py", "exec"), names)
path = "compiler/src/backend/completion/bridge.c"
text = open(path).read()
for old, new in names["FAULTS"][sys.argv[1]]:
    assert text.count(old) == 1, old
    text = text.replace(old, new)
open(path, "w").write(text)
