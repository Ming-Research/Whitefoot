import Fixtures.CallBoundaries
import Whitefoot.StateCallsAgree
import Whitefoot.EntryRegions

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

def types := "struct Index {
  value: u64;
  spare: u64;
  invariant bounded(it): it.value < 16_u64;
}

struct Holder {
  part: Index;
  count: u64;
}

"

def over (parameter : String) : SourceProgram :=
  Declarations.extra (types ++ "fn f(a: &" ++ parameter ++ ") -> r: unit pure {\n  return unit;\n}")

/-- A caller passes the whole and a reference to one field of its payload,
which the callee writes. The invariant reads `value` alone. -/
def beside (written : String) : SourceProgram := Declarations.extra (types ++ "fn f(a: &Option<Index>, b: &u64) -> r: unit writes(b) {
  set b^ = 1_u64;
  return unit;
}

fn g(o: &Option<Index>) -> r: unit writes(o) {
  match &o^ {
    Some(value: it) => {
      f(a: o, b: &it^." ++ written ++ ");
    }
    None() => {
    }
  }
  return unit;
}")

/-- The contract paths below `a`, those of the state's signature first. -/
def paths (p : SourceProgram) : Option (List (List String) × List (List String)) :=
  (readParallel (Review2428.choose p) p).toOption.bind fun r =>
    letI := r.built.typeSys
    (boundaries r).findSome? fun (d, b) => if (readFn d).params.head? == some "a" then
      (r.params.entry (readFn d)).map fun sig =>
        ((writtenSig d sig).contractPaths "a", b.contractPaths "a") else none

def parameters := ["Index", "Holder", "Array<Index, 3>", "[Index]", "Run<Index>", "Option<Index>", "Slots<Index, 3>"]

#eval parameters.map fun p => (p, Review2428.faults (over p), paths (over p))
#eval ["spare", "value"].map fun w => (w, callVerdicts (beside w), Review2428.faults (beside w), paths (beside w))

deriving instance Repr for ObservationStep

/-- The regions a caller compares of `a` for its contract alone. -/
def regions (p : SourceProgram) : Option (List ObservationPath) :=
  (readParallel (Review2428.choose p) p).toOption.bind fun r =>
    (boundaries r).findSome? fun (d, _) => if (readFn d).params.head? == some "a" then
      (r.params.entry (readFn d)).map fun sig =>
        (RegionReads.clausesOf (formalReads r.input.chapterSetting sig "a")).regions r.input.chapterSetting (fun _ => none) true else none

#eval parameters.map fun p => (p, repr (regions (over p)))

end Kernel.ReadProgram.Fixtures.CarriedReads
