import sys
variant, derived, testing = sys.argv[1:4]
STUB = "def Kernel.State.readMeasures {s : Kernel.StateSetting} (st : Kernel.State s) : Kernel.State s := st\n"
def turn(src, name):
    out = []
    for i, l in enumerate(open(src).read().split("\n"), 1):
        l = l.replace("import Fixtures.DerivedObligations", "import Fixtures.TmpDerived")
        if variant == "main":
            l = l.replace("ObligationProblem.derives ", "IntervalTheory.derives _ ")
            l = l.replace("ObligationProblem.contra", "IntervalTheory.contra").replace("ObligationProblem.sup", "IntervalTheory.sup")
            l = l.replace("import Whitefoot.ObligationProblem.Derives", "import Whitefoot.IntervalTheory")
            if "r.valueMeasures.any" in l:
                l = "      | .rel _ => false"
            if l == "open Kernel RelProbe StateProbe" and name == "TmpDerived":
                out.insert(out.index("namespace DerivedObligations"), STUB)
        if l.startswith("#guard "):
            l = f'#eval IO.println ("G {name} {i} " ++ toString (({l[7:]} : Bool)))'
        out.append(l)
    open(f"proof/Fixtures/{name}.lean", "w").write("\n".join(out) + "\n")
turn(derived, "TmpDerived")
turn(testing, "TmpTesting")
