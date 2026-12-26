import Fixtures.MapMeasures
import Fixtures.ReadCover

/-!
# The accesses of a run under a function's declared row (#2097)

`RowKindCovered` and `GuardReadsCovered` say that an access at a place a
function was passed lies under a place that each cut of a path its body
exhibits reaches. The entry of the declared row that states the access is one
of these cuts [EFF-2]. Here both are counted on runs, for the accesses of a step
and for the reads of a guard, whose test the machine evaluates after the row
that begins the statement.

Each count has its controls: a row that lacks the entry, a `reads` entry for a
write, and an entry whose selected places alone are taken, under which the
number of a map's selected entries does not lie.
-/

namespace RowCuts

open Kernel OwnFixture ViewsFixture Probe.Calls

/-- How many accesses there are at places `f1` was passed, and how many of them
lie: under each cut of a path its body exhibits, a write's a written one; under
an entry of its row, a write's a `writes` entry; and under a place such an entry
selects, with no word a position reads and no number of a map's entries. -/
structure Counts where
  passed : Nat
  cuts : Nat
  declared : Nat
  selected : Nat
  deriving DecidableEq, Repr

instance : ToString Tally where
  toString t := toString (t.passed, t.cuts, t.declared, t.selected)

/-- The counts of `accs`, each a place with the store it is accessed in, at node
`j` in frame `f` of machine `m`. `row` stands in for the declared row. -/
def countIn (x : Both) (m : Machine Pt) (f : Frame Pt) (j : Nat) (write : Bool) (accs : List (Store × Place))
    (row : Option EffRow) : Option Counts := do
  let g ← x.prog.fn? (fnName 1)
  let b ← g.body
  let paths := ((exhibited x.prog g.boundary b).filter fun e => !write || e.write).map (·.path)
  let entries : List CodePath := ((row.getD g.boundary.row).filter fun e => !write || e.cat == .writes).map fun e =>
    ⟨.refParam e.root, e.steps⟩
  let passed := accs.filter fun (now, q) => ReadCover.passedTo x f j now q
  let under := fun (now : Store) (q : Place) (p : CodePath) =>
    (ReadCover.reachedIn x m f j write now p).any (·.covers q)
  let cuts := passed.filter fun (now, q) => paths.any fun p =>
    (List.range (p.steps.length + 1)).all fun n => under now q { p with steps := p.steps.take n }
  let declared := passed.filter fun (now, q) => entries.any (under now q)
  let selected := passed.filter fun (now, q) => entries.any fun p =>
    ((x.states (fnName 1) (x.map.node 1 j)).resolve p).isSome &&
      ((ReadCover.reachedIn x m f j true now p Sel.places).any (·.covers q))
  return ⟨passed.length, cuts.length, declared.length, selected.length⟩

/-- The machine at the step of `f1`'s node `j`. -/
def machineAt (x : Both) (j : Nat) : Machine Pt :=
  (checkFrom x.tc x.low (· == (1, j)) 400 (Machine.start x.low) [] [] [] [] []).machine

/-- The counts of the reads, or the writes, of that step's row. -/
def ofStep (x : Both) (j : Nat := 0) (write : Bool := false) (row : Option EffRow := none) : Option Counts := do
  let m := machineAt x j
  let (st, f) ← rootFrame m
  guard (f.point == (1, j))
  let .ok _ evs _ := execRow st.reach (x.low.rowAt f.point f.act) m.store [] | none
  let accs := RowEvent.accesses evs
  countIn x m f j write ((List.range accs.length).filterMap fun n =>
    (accs[n]?).bind fun a => (rowStoreBefore x.low m st f n).bind fun now =>
      if a.writes == write then some (now, a.place) else none) row

/-- The counts of the reads of the guard of the atomic statement `f1`'s node `j`
begins, which the machine evaluates in the store of the statement's point. -/
def ofGuard (x : Both) (j : Nat := 0) (row : Option EffRow := none) : Option Counts := do
  let m := machineAt x j
  let (_, f) ← rootFrame m
  guard (f.point == (1, j))
  let waits ← Kernel.pick x.low {} m
  let (st, g) ← rootFrame waits
  guard (g.act == f.act)
  let .atomic o h [] _ := st.mode | none
  guard h.words.isEmpty
  let .ok (_, reads) := evalTest [o] (h.test []) waits.store [] | none
  let now := waits.store
  countIn x { m with store := now } f j false (reads.map fun a => (now, a.place)) row

/-! ## An element of a ring, and one through a reference a loop moves -/

/- Two of the three reads are of the words that say which slot `r[i]` is. -/
#eval expectEq "a ring's element under `reads(r[i])`" (ofStep ReadCover.ringElement) (some ⟨3, 3, 3, 1⟩)
#eval expectEq "a ring's element under an empty row" (ofStep ReadCover.ringElement (row := some [])) (some ⟨3, 3, 0, 0⟩)
#eval expectEq "an element through a reference a loop moves, under `reads(t)`"
  (ofStep ReadCover.cursor 3) (some ⟨3, 3, 3, 3⟩)

/-! ## The number of selected entries -/

/-- `main` selects two entries of a map and passes them to
`f1(es: &Entries<u8>) reads(es)`, whose body reads `es^.len`. -/
def entryNumber : Both where
  low := MapMeasures.mapMain MapMeasures.twoKeys [[MapMeasures.pick], [MapMeasures.ask [.ref (via "picked")]]]
    [MapMeasures.size [rowReads "es"]]
  prog := [
    fn 0 (bnd [] []) [step 1, step 2, (callTo 1 [.ref [own "table"]] 1, [3], []), step 4, done],
    fn 1 (bnd [refP "es" "Entries<u8>"] [ent .reads "es" []] ["u64"])
      [step 1 [rd (par "es" [.measure "len"])], gives "u64"]]
  nodes := [[0, 1, 2, 3, 4], [0, 1]]

/- The number lies under what the entry `es` reaches and under none of the
entries it selects. No step of a path of chapter 9's writes a selection by keys,
so `main`'s argument is told as the whole map, which the clause of the arguments
refuses; the counts are of `f1`. -/
#eval expectEq "the number of selected entries under `reads(es)`"
  (entryNumber.refusedBy, (checkRun entryNumber.low).findings.take 3, ofStep entryNumber)
  (["arguments"], [], some ⟨1, 1, 1, 0⟩)

/-! ## The state of an object the caller has open -/

def stateWritten : Both := ReadCover.stateWritten [wr (par "x")]

#eval expectEq "a state's word written by a call, under `writes(x)`"
  (ofStep stateWritten 0 true) (some ⟨1, 1, 1, 1⟩)
#eval expectEq "a state's word written by a call, under `reads(x)` and under an empty row"
  ([[ent .reads "x" []], []].map fun row => ofStep stateWritten 0 true (some row))
  [some ⟨1, 1, 0, 0⟩, some ⟨1, 1, 0, 0⟩]

/-! ## A guard's reads -/

def guarded : Both := ReadCover.guardedElement [rd (par "r" [.index "i"])]

#eval expectEq "a guard's read of a ring's element under `reads(r[i])`" (ofGuard guarded) (some ⟨3, 3, 3, 1⟩)
#eval expectEq "a guard's read of a ring's element under an empty row"
  (ofGuard guarded (row := some [])) (some ⟨3, 3, 0, 0⟩)
/- The row that begins the statement makes none of these reads. -/
#eval expectEq "the row that begins the statement" ((ofStep guarded).map (·.passed)) (some 0)

end RowCuts
