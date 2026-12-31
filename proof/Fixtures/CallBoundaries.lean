import Fixtures.ProgramCalls
import Fixtures.Review2428
import Whitefoot.ReadProgram.EffectRows

/-!
# Boundaries read from whole programs (FN-1, REF-4, PRE-1, EFF-1)

`&Entries<V>` is no range kind of TYPE-8, so chapter 9 reads it as an ordinary
reference. A state reaches the selected entries by their numbers and lists the
parameter among its ranges. The conformance case
`fn10-pos-incoming-key-set-selection` has one, and chapter 9 accepts its calls.
Asking the two marks to be equal refuses that program's own reading.
-/

namespace Kernel.ReadProgram.Fixtures.CallBoundaries

open Review2428 (testRead)

/-- Each source function's boundary with its declaration. -/
def boundaries (r : Parallel) : List (Tree × Boundary Ty RelClause) :=
  (r.built.source.decls.filter (·.prod == "fn_decl")).filterMap fun d =>
    (boundaryOf r.calls.functions (readFn d).name).map (d, ·)

/-- The marks compared with no account of the selected entries. -/
def marksEqual (r : Parallel) : Bool :=
  (boundaries r).all fun (d, b) => b.params.all fun q =>
    (q.mode == .rangeRef) == (writtenRanges d).any (·.1 == q.name)

def runsAgree (r : Parallel) : Bool :=
  (boundaries r).all fun (d, b) => b.params.all fun q =>
    q.overRun r.input.chapterSetting MT.owned == (writtenRanges d).any (·.1 == q.name)

#guard callVerdicts incomingEntries == some []
#guard testRead incomingEntries fun r => (boundaries r).length == 2
#guard testRead incomingEntries (!marksEqual ·)
#guard testRead incomingEntries runsAgree
#guard Review2428.agrees incomingEntries

-- Of the three references of `walk` the last alone is over a run.
#guard testRead incomingEntries fun r => (boundaries r).any fun (_, b) =>
  b.params.map (fun q => (q.name, q.mode == .ref, q.overRun r.input.chapterSetting MT.owned)) ==
    [("m", true, false), ("keys", true, false), ("entries", true, true)]

-- An ordinary range has both marks, and a plain reference neither.
#guard [Review2428.runTy, Review2428.rangeTy, Review2428.validIndex].all fun p =>
  testRead p fun r => marksEqual r && runsAgree r

/-- A row that reads the length of a range and none of its elements. -/
def rangeLength : SourceProgram := Declarations.extra "fn count(a: &[u8]) -> r: u64 reads(a.len) {\n  return a^.len;\n}"

-- The two chapters read one entry of it, which ends at the length.
#guard Review2428.faults rangeLength == []
#guard testRead rangeLength fun r => (boundaries r).any fun (d, c) => (readFn d).params == ["a"] &&
  ((r.calls.points.bodies.parts.lookup (readFn d).name).join).any fun b =>
    letI : DecidableEq Ty := Ty.decEq
    b.body.row.map (·.path) == [{ param := "a", steps := [.measure Layout.len] }] &&
      (r.calls.nodeStates (readFn d).name 0).sameRow c.row b.body.row

/-- A function of this boundary with no source body, as a host call names it. -/
def hostOf (r : Parallel) (d : Tree) (b : Boundary Ty RelClause) : CallTarget :=
  Prelude.hostTarget r.input.cells { name := (readFn d).name, boundary := b, body := none, host := true } false

-- A host function receives its arguments as a source function of the same
-- declaration does, and its declaration lists the same ranges.
def passedAlike (r : Parallel) : Bool :=
  (boundaries r).all fun (d, b) =>
    let s : Prelude.Specialization :=
      { fn := { name := (readFn d).name, boundary := b, body := none }, consts := []
        contract := { params := [], result := "", requires := [], ensures := [] } }
    (hostOf r d b).params == (readFn d).modes && appliedRanges s == writtenRanges d &&
      b.params.all fun q => q.passed r.input.chapterSetting MT.owned == Prelude.passedAs q

#guard [incomingEntries, Review2428.runTy, Review2428.rangeTy, Review2428.validIndex, Review2428.slicing].all fun p =>
  testRead p passedAlike

-- Passed by the boundary's own mode, the selected entries would be no argument.
#guard testRead incomingEntries fun r => (boundaries r).any fun (d, b) =>
  let map : Place := ⟨.constant "map", []⟩
  let taken (ps : List (String × PassMode)) : Bool :=
    (passArgs (ps.filter (·.1 == "entries")) [.range map.keyedBase [map.entry [1]] [map]]).toOption.isSome
  taken (hostOf r d b).params && !taken (b.params.map fun q => (q.name, q.mode))

-- The regions are compared entry by entry: a row with its first entry removed
-- is not the one the state holds.
def rowsRead (change : List Entry → List Entry) (r : Parallel) : Bool :=
  (boundaries r).all fun (d, b) =>
    ({ b with row := change b.row } : Boundary Ty RelClause).regionsRead r.input.chapterSetting (readFn d).name

#guard testRead incomingEntries (rowsRead id)
#guard testRead incomingEntries (!rowsRead (·.drop 1) ·)

-- The row a caller reads is the one the built declaration writes, a range and an
-- index below it included.
def rowsWritten (r : Parallel) : Bool :=
  (boundaries r).all fun (d, b) =>
    b.rowEntries .reads == writtenEffects d "reads" && b.rowEntries .writes == writtenEffects d "writes"

#guard [incomingEntries, Review2428.slicing, Review2428.validIndex, Review2428.validWrite].all fun p =>
  testRead p rowsWritten
#guard testRead Review2428.slicing fun r => (boundaries r).any fun (_, b) =>
  b.rowEntries .reads == [("a", ["[", "i", "..", "j", "]", "[", "k", "]"])]

-- EFF-1 refuses an index that names a constant, so the reader leaves the name
-- as it is written instead of reading the constant's in its place.
def constantIndex := Declarations.extra
  "const n: u64 = 1_u64;\n\nfn f(a: &Array<u8, 3>) -> r: u8 reads(a[n]) {\n  return a^[n];\n}"

#guard (readParallel (Review2428.choose constantIndex) constantIndex).toOption.any fun r =>
  rowsWritten r && (boundaries r).any fun (_, b) => b.rowEntries .reads == [("a", ["[", "n", "]"])]

end Kernel.ReadProgram.Fixtures.CallBoundaries
