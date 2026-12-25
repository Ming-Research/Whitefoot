"""Temporary: times each guard of a fixture by itself, as a module of its own."""
import subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
SRC = "proof/Fixtures/DerivedObligationsTesting.lean"
text = open(SRC).read().split("\n")
at = [i for i, l in enumerate(text) if l.startswith("#guard")]
def one(i):
    out = ["--" if k in at and k != i else l for k, l in enumerate(text)]
    name = f"TmpProbe{i + 1}"
    open(f"proof/Fixtures/{name}.lean", "w").write("\n".join(out))
    t = time.time()
    p = subprocess.run(["timeout", "120", "lake", "build", f"Fixtures.{name}"], cwd="proof",
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    s = f"{time.time() - t:6.1f} s exit {p.returncode} line {i + 1}: {text[i][:120]}"
    if p.returncode not in (0, 124):
        s += "\n" + "\n".join("    " + l[:300] for l in p.stdout.split("\n") if "error" in l)[:1500]
    return s
with ThreadPoolExecutor(4) as ex:
    for r in ex.map(one, at):
        print(r, flush=True)
