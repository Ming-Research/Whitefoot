"""Temporary: times each guard of DerivedObligationsTesting by itself."""
import os, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
T = "proof/Whitefoot/ObligationProblem/Translate.lean"
SRC = "proof/Fixtures/DerivedObligationsTesting.lean"
OLD = "def proves (p : Problem) : Bool := decide p.WellFormed && decide (Der.deriveCanon p = .proved)"
NEW = '''def probeSizes (p : Problem) : String :=
  let e := Der.elaborate p .negated
  let c := e.ctx Der.Strategy.canon
  s!"PROBLEM atoms {e.atomCount} lits {e.st.lits.length} bounds {e.st.bounds.length} facts {e.st.facts.length} insts {e.st.insts.length} defs {e.st.defs.length} choices {e.st.choices.length} reads {e.st.reads.length} pairs {c.pairs.length} items {(c.items e.st.lits).length} gains {c.gains.length} wf {decide p.WellFormed} ceil {e.ceiling.isSome}"
def probeAt (p : Problem) (n : Nat) : Bool :=
  let e := Der.elaborate p .negated
  (e.ctx Der.Strategy.canon).refutes n e.st.lits
def proves (p : Problem) : Bool :=
  dbgTrace (probeSizes p) fun _ =>
  let a := probeAt p 0
  dbgTrace s!"level 0: {a}" fun _ =>
  let b := a || probeAt p 1
  dbgTrace s!"level 1: {b}" fun _ =>
  let c := b || probeAt p 2
  dbgTrace s!"level 2: {c}" fun _ => decide p.WellFormed && c'''
if sys.argv[1] == "patch":
    s = open(T).read()
    assert s.count(OLD) == 1
    open(T, "w").write(s.replace(OLD, NEW))
    sys.exit()
text = open(SRC).read().split("\n")
at = [i for i, l in enumerate(text) if l.startswith("#guard")]
def one(i):
    out = []
    for k, l in enumerate(text):
        out.append("--" if k in at and k != i else ("#eval " + l[len("#guard "):] if k == i else l))
    name = f"probe{i + 1}.lean"
    open("proof/" + name, "w").write("\n".join(out))
    p = subprocess.Popen(["timeout", "120", "lake", "lean", name], cwd="proof", stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, text=True)
    t = time.time(); lines = []
    for l in p.stdout:
        if re.search(r"PROBLEM|level|error|true|false", l):
            lines.append(f"    {time.time() - t:6.1f} {l.strip()[:300]}")
    p.wait()
    return f"{time.time() - t:6.1f} s exit {p.returncode} line {i + 1}: {text[i][:150]}\n" + "\n".join(lines)
with ThreadPoolExecutor(4) as ex:
    for r in ex.map(one, at):
        print(r, flush=True)
