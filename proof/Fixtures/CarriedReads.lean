import Fixtures.CallBoundaries
import Whitefoot.StateCallsAgree

/-!
# The reads of carried invariants in two chapters (INV-2, EFF-5)

An invariant that a parameter's type carries to a part is read by a state as a
clause of its own (`Lifted.clause`). Its bound variable for a subscript ranges
below the length of what is selected, and a payload selection is guarded by the
variant. EFF-5's footprint has the reads of the declared invariant alone
(`Lifted.reads`).
-/

namespace Kernel.ReadProgram.Fixtures.CarriedReads

open CallBoundaries (boundaries)

def over (parameter : String) (relation : String := "it.value < 16_u64") : SourceProgram := Declarations.extra
  s!"struct Index \{\n  value: u64;\n  spare: u64;\n  invariant bounded(it): {relation};\n}\n\nstruct Holder \{\n  part: Index;\n  count: u64;\n}\n\nfn f(a: &{parameter}) -> r: unit pure \{\n  return unit;\n}"

/-- The contract paths below `a`, those of the state's signature first. -/
def paths (p : SourceProgram) : Option (List (List String) × List (List String)) :=
  (readParallel (Review2428.choose p) p).toOption.bind fun r =>
    letI := r.built.typeSys
    (boundaries r).findSome? fun (d, b) => if (readFn d).name.endsWith "f" then
      (r.params.entry (readFn d)).map fun sig =>
        ((writtenSig d sig).contractPaths "a", b.contractPaths "a") else none

def parameters := ["Index", "Holder", "Array<Index, 3>", "[Index]", "Run<Index>", "Option<Index>", "Slots<Index, 3>"]

#eval parameters.map fun p => (p, Review2428.faults (over p), paths (over p))

end Kernel.ReadProgram.Fixtures.CarriedReads
