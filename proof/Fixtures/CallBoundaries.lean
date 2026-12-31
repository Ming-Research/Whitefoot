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
