import re, subprocess, sys
variant = sys.argv[1]
derived, problems, refs = sys.argv[2:5]
STUB = "def Kernel.State.readMeasures {s : Kernel.StateSetting} (st : Kernel.State s) : Kernel.State s := st\n"
def turn(src, name):
    out = []
    for i, l in enumerate(open(src).read().split("\n"), 1):
        if name == "TmpProblems" and l.startswith("/-! ## A reference a loop rebinds"):
            out.append("end ObligationProblems")
            break
        l = l.replace("ObligationProblem.derives ", "IntervalTheory.derives _ ")
        l = l.replace("ObligationProblem.contra", "IntervalTheory.contra").replace("ObligationProblem.sup", "IntervalTheory.sup")
        l = l.replace("import Whitefoot.ObligationProblem.Derives", "import Whitefoot.IntervalTheory").replace("import Fixtures.SourcedReads", "import Whitefoot.IntervalTheory")
        if variant == "main" and "r.valueMeasures.any" in l:
            l = "      | .rel _ => false"
        if l.startswith("#guard "):
            l = f'#eval IO.println ("G {name} {i} " ++ toString (({l[7:]} : Bool)))'
        if variant == "main" and l == "open Kernel RelProbe StateProbe" and name == "TmpDerived":
            out.insert(out.index("namespace DerivedObligations"), STUB)
        out.append(l)
    open(f"proof/Fixtures/{name}.lean", "w").write("\n".join(out) + "\n")
turn(derived, "TmpDerived")
turn(problems, "TmpProblems")
if variant == "main":
    turn(refs, "TmpRefs")
if variant == "branch":
    old = subprocess.run(["git", "show", "90ff58f84326e332e5e8d3ee748a82c88d0991df:proof/Whitefoot/IntervalTheory.lean"], check=True, capture_output=True, text=True).stdout
    open("proof/Whitefoot/IntervalTheory.lean", "w").write(old)
    p = "proof/Fixtures/States.lean"
    s = open(p).read()
    s = s.replace("import Whitefoot.ObligationProblem.Derives", "import Whitefoot.IntervalTheory")
    s = s.replace("ObligationProblem.contra", "IntervalTheory.contra").replace("ObligationProblem.sup", "IntervalTheory.sup")
    s = s.replace("Bool := ObligationProblem.derives", "Bool := IntervalTheory.derives stSetting")
    s = re.sub(r"(?m)^#guard ", "#eval ", s)
    open(p, "w").write(s)
