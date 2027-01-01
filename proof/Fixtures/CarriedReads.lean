import Fixtures.CallBoundaries
import Fixtures.ContractPaths
import Whitefoot.StateCallsAgree
import Whitefoot.EntryRegions

/-!
# The reads of carried invariants in two chapters (INV-2, EFF-5)

An invariant that a parameter's type carries to a part is read by a state as a
clause of its own (`Lifted.clause`). Its bound variable for a subscript ranges
below the length of what is selected, and a payload selection is guarded by the
variant, of which a state reads the tag alone (`Rel.readUses`). EFF-5's footprint
has the reads of the declared invariant alone (`Lifted.reads`), and a write that
spares them spares the length and the tag too (`sparedAlong`).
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
def paths (p : SourceProgram) : Option (List (Bool × List String) × List (Bool × List String)) :=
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
#guard paths (over "Index") == some ([(false, [".", "value"])], [(false, [".", "value"])])
#guard paths (over "Holder") == some ([(false, [".", "part", ".", "value"])], [(false, [".", "part", ".", "value"])])
#guard ["Index", "Holder"].all fun p => read (over p)

-- Below a subscript a state reads the length as well, captured where the parameter is a
-- run or a slice, and below a payload the tag.
#guard [("Array<Index, 3>", false), ("[Index]", true), ("Run<Index>", true), ("Slots<Index, 3>", false)].all fun (p, held) =>
  paths (over p) == some ([(held, [".", "len"]), (false, [])], [(false, [])])
#guard paths (over "Option<Index>") == some
  ([(false, [".", "Some", ".", ""]), (false, [".", "Some", ".", "value", ".", "value"])],
    [(false, [".", "Some", ".", "value", ".", "value"])])

-- So the boundary of each declaration is what its source writes.
#guard parameters.all fun p => read (over p)
-- And chapter 9 compares nothing that no state reads.
#guard parameters.all fun p => (paths (over p)).any fun (state, chapter9) => contractsAgree state chapter9

-- A written test of a variant. EFF-5 compares the whole value, and the state knows it whole.
def tested : SourceProgram :=
  Declarations.extra (types ++ "fn f(a: &Option<Index>) -> r: unit pure contract {\n  requires a^ is Some;\n} {\n  return unit;\n}")
#guard Review2428.faults tested == []
#guard (paths tested).any fun (state, chapter9) => state.contains (false, [".", "Some", ".", ""]) &&
  state.contains (false, []) && chapter9.contains (false, [])
#guard read tested

-- What the comparison of the two chapters refuses: a read of a whole value where
-- chapter 9 compares one field of its payload, a tag it compares nothing under, and a
-- path of chapter 9 that no read of the state's takes.
def field : Bool × List String := (false, [".", "Some", ".", "value"])
def tag (v : String) : Bool × List String := (false, [".", v, ".", ""])
#guard contractsAgree [tag "Some", field] [field]
#guard !contractsAgree [(false, []), field] [field]
#guard !contractsAgree [tag "None", field] [field]
#guard !contractsAgree [tag "Some"] [field]
#guard !contractsAgree [field] [field, (false, [])]

-- A length below the path, captured or not. Chapter 9 compares no write with one that it
-- takes as captured, so a state that reads the places for it is refused.
def length (held : Bool) : Bool × List String := (held, [".", "len"])
#guard [false, true].all fun held => contractsAgree [length held, (false, [])] [(false, [])]
#guard !contractsAgree [length false, field] [field]
#guard [false, true].all fun held => contractsAgree [length held] [length held] &&
  !contractsAgree [length held] [length !held]

-- EFF-5 admits a write beside the field that the invariant reads.
#guard callVerdicts (beside "spare") == some []
#guard callVerdicts (beside "value") == some ["EFF-5 f(a: o, b: &it^.value);"]

/-- A requirement whose terms cancel, beside a write of a field of the same value. EFF-5
compares every place that the clause reads, and the value of the clause plays no part. -/
def cancelled (written : String) : SourceProgram := Declarations.extra (types ++
  "fn f(a: &Index, b: &u64) -> r: unit writes(b) contract {
  requires a^.spare - a^.spare <= 1_u64;
} {
  set b^ = 1_u64;
  return unit;
}

fn g(o: &Holder) -> r: unit writes(o) {
  f(a: &o^.part, b: &o^." ++ written ++ ");
  return unit;
}")

#guard callVerdicts (cancelled "part.spare") == some ["EFF-5 f(a: &o^.part, b: &o^.part.spare);"]
#guard callVerdicts (cancelled "count") == some []

/-- A call that gives a whole value and its payload to a callee that writes the payload.
A test of the variant in the callee's contract compares the whole value. -/
def payloadBeside (contract : String) : SourceProgram := Declarations.extra (
  "fn f(a: &Option<u64>, b: &u64) -> r: unit writes(b) " ++ contract ++ "{
  set b^ = 1_u64;
  return unit;
}

fn g(o: &Option<u64>) -> r: unit writes(o) {
  match &o^ {
    Some(value: it) => {
      f(a: o, b: it);
    }
    None() => {
    }
  }
  return unit;
}")

#guard callVerdicts (payloadBeside "contract {\n  requires a^ is Some;\n} ") == some ["EFF-5 f(a: o, b: it);"]
#guard callVerdicts (payloadBeside "") == some []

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

-- The guard reads the tag, which no write of a payload changes.
#guard regions (over "Option<Index>") == some [[.payload "Some" ""], [.payload "Some" "value", .field "value"]]

/-! ## What a test of a variant observes

The parts observed of a value along the region of the guard, for each of three
writes: of the payload, of another variant, and of the whole value. -/

/-- Whether two values are observed alike along the regions `os` of `a`'s referent. -/
def alike (p : SourceProgram) (os : List ObservationPath) (x y : Option Owned) : Option Bool :=
  (readParallel (Review2428.choose p) p).toOption.bind fun r =>
    let σ := r.input.chapterSetting
    (boundaries r).findSome? fun (d, _) => if (readFn d).params.head? == some "a" then
      (r.params.entry (readFn d)).bind fun sig => (sig.params.lookup "a").bind fun (ty, _) =>
        (σ.referent ty).map fun ty => os.all fun o =>
          observePath σ (fun _ => none) o [] ty x false == observePath σ (fun _ => none) o [] ty y false
    else none

/-- `Some` of an index with these two fields, by the variants' order in PRE-1. -/
def some_ (value spare : Int) : Owned :=
  .agg false 1 (.full (.agg false 0 (.full (.int 64 false value) (.full (.int 64 false spare) .nil))) .nil)
def none_ : Owned := .agg false 0 .nil

def guard_ : List ObservationPath := [[.payload "Some" ""]]

#guard alike (over "Option<Index>") guard_ (some (some_ 1 2)) (some (some_ 3 4)) == some true
#guard alike (over "Option<Index>") [[]] (some (some_ 1 2)) (some (some_ 3 4)) == some false
#guard alike (over "Option<Index>") guard_ (some (some_ 1 2)) (some none_) == some false
#guard alike (over "Option<Index>") guard_ (some (some_ 1 2)) none == some false

-- The tag's part lies at the value itself, and a write at or above it ends it, whatever
-- it writes. A write below the value is under no such part.
#guard (readParallel (Review2428.choose (over "Option<Index>")) (over "Option<Index>")).toOption.any fun (r : Parallel) =>
  let σ := r.input.chapterSetting
  (boundaries r).any fun (d, _) => (readFn d).params.head? == some "a" &&
    ((r.params.entry (readFn d)).bind fun sig => (sig.params.lookup "a").bind fun (ty, _) => σ.referent ty).any fun ty =>
      (observePath σ (fun _ => none) [.payload "Some" ""] [] ty (some (some_ 1 2)) false).all fun part =>
        part.path == [] && part.prefixOnly

end Kernel.ReadProgram.Fixtures.CarriedReads
