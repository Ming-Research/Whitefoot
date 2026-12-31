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

-- Each declaration is accepted.
#guard parameters.all fun p => Review2428.faults (over p) == []

/-- Whether the boundaries of the program are what its source writes. -/
def read (p : SourceProgram) : Bool :=
  (readParallel (Review2428.choose p) p).toOption.any fun (r : Parallel) =>
    letI := r.built.typeSys
    letI : DecidableEq r.input.chapterSetting.Ty := inferInstanceAs (DecidableEq MT)
    callReading r.built.source r.params MT.owned r.calls.functions

-- Through fields alone the two chapters list the same reads.
#guard paths (over "Index") == some ([[".", "value"]], [[".", "value"]])
#guard paths (over "Holder") == some ([[".", "part", ".", "value"]], [[".", "part", ".", "value"]])
#guard ["Index", "Holder"].all fun p => read (over p)

-- Below a subscript a state reads the length as well, and below a payload what
-- holds the variant. So `BoundaryRead.contract` is false of these boundaries.
#guard ["Array<Index, 3>", "[Index]", "Run<Index>", "Slots<Index, 3>"].all fun p =>
  paths (over p) == some ([[".", "len"], []], [[]]) && !read (over p)
#guard paths (over "Option<Index>") ==
  some ([[], [".", "Some", ".", "value", ".", "value"]], [[".", "Some", ".", "value", ".", "value"]])
#guard !read (over "Option<Index>")

-- EFF-5 admits a write beside the field that the invariant reads.
#guard callVerdicts (beside "spare") == some []
#guard callVerdicts (beside "value") == some ["EFF-5 f(a: o, b: &it^.value);"]

/-- The same callee given two references of the caller's own. -/
def separate (payload : String) : SourceProgram := Declarations.extra (types ++ "fn f(a: &Option<" ++ payload ++ ">, b: &u64) -> r: unit writes(b) {
  set b^ = 1_u64;
  return unit;
}

fn g(o: &Option<" ++ payload ++ ">, c: &u64) -> r: unit writes(c) {
  f(a: o, b: c);
  return unit;
}")

#guard ["Index", "u64"].all fun p => callVerdicts (separate p) == some []

deriving instance DecidableEq for ObservationStep

/-- The regions a caller compares of `a` for its contract alone. -/
def regions (p : SourceProgram) : Option (List ObservationPath) :=
  (readParallel (Review2428.choose p) p).toOption.bind fun r =>
    (boundaries r).findSome? fun (d, _) => if (readFn d).params.head? == some "a" then
      (r.params.entry (readFn d)).map fun sig =>
        (RegionReads.clausesOf (formalReads r.input.chapterSetting sig "a")).regions r.input.chapterSetting (fun _ => none) true else none

#guard regions (over "Index") == some [[.field "value"]]
#guard regions (over "Holder") == some [[.field "part", .field "value"]]
#guard ["Array<Index, 3>", "[Index]", "Run<Index>", "Slots<Index, 3>"].all fun p =>
  regions (over p) == some [[.measure "len"], [.every, .field "value"]]

-- The guard's read is of the whole value, whose parts the caller may write.
#guard regions (over "Option<Index>") == some [[], [.payload "Some" "value", .field "value"]]

end Kernel.ReadProgram.Fixtures.CarriedReads
