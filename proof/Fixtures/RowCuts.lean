import Fixtures.ReadCoverTesting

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
structure Tally where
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
    (row : Option EffRow) : Option Tally := do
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
  (checkFrom x.tc {} x.low (· == (1, j)) 400 (Machine.start x.low) [] [] [] [] []).machine

/-- The counts of the reads, or the writes, of that step's row. -/
def ofStep (x : Both) (j : Nat := 0) (write : Bool := false) (row : Option EffRow := none) : Option Tally := do
  let m := machineAt x j
  let (st, f) ← rootFrame m
  guard (f.point == (1, j))
  let .ok _ evs _ := execRow st.reach (x.low.rowAt f.point f.act) m.store [] | none
  let accs := RowEvent.accesses evs
  countIn x m f j write ((List.range accs.length).filterMap fun n =>
    (accs[n]?).bind fun a => (rowStoreBefore x.low m st f n).bind fun now =>
      if a.writes == write then some (now, a.place) else none) row

/-- The guard's reads before filtering out the states the statement opens. -/
private def guardReads (o : ObjId) (h : Atomic) (store : Store) : Option (List Access) := do
  let .ok (_, reads) := evalTest (h.held o) (h.test []) store [] | none
  return reads

-- Naming the cancellation twice holds it once and keeps both reads.
#guard
  let stop : ObjId := ([], 1)
  let fired : Place := ⟨.state stop, [0]⟩
  let store : Store := { roots := [(.state stop, .owned (strct [bool true]))] }
  let header : Atomic := { beside := [stop, stop], test := fun _ => guardTest [fired, fired] (fun _ => true) }
  (guardReads ([], 0) header store).map (fun reads => reads.map (·.place)) == some [fired, fired]

/-- The counts of the reads of the guard of the atomic statement `f1`'s node `j`
begins, which the machine evaluates in the store of the statement's point. -/
def ofGuard (x : Both) (j : Nat := 0) (row : Option EffRow := none) : Option Tally := do
  let m := machineAt x j
  let (_, f) ← rootFrame m
  guard (f.point == (1, j))
  let waits ← Kernel.pick x.low {} m
  let (st, g) ← rootFrame waits
  guard (g.act == f.act)
  let .atomic o h [] _ := st.mode | none
  guard h.words.isEmpty
  let reads ← guardReads o h waits.store
  let now := waits.store
  countIn x { m with store := now } f j false (reads.map fun a => (now, a.place)) row

/-! ## An element of a ring, and one through a reference a loop moves -/

/- Two of the three reads are of the words that say which slot `r[i]` is. -/
#eval expectEq "a ring's element under `reads(r[i])`" (ofStep ReadCover.ringElement) (some ⟨3, 3, 3, 1⟩)
#eval expectEq "a ring's element under an empty row" (ofStep ReadCover.ringElement (row := some [])) (some ⟨3, 3, 0, 0⟩)
#eval expectEq "an element through a reference a loop moves, under `reads(t)`"
  (ofStep ReadCover.cursor 3) (some ⟨3, 3, 3, 3⟩)

/-! ## The number of selected entries -/

/-- `f1(es: &Entries<u8>, i: u64) reads(es)`, whose body reads `es^.len`. -/
def entryNumber : Both :=
  ReadCoverTesting.entriesCounted [rowReads "es"] [ent .reads "es" []] ReadCoverTesting.countRead

/- The number lies under what the entry `es` reaches and under none of the
entries it selects. -/
#eval expectEq "the number of selected entries under `reads(es)`" (ofStep entryNumber) (some ⟨1, 1, 1, 0⟩)
#eval expectEq "the number of selected entries under an empty row"
  (ofStep entryNumber (row := some [])) (some ⟨1, 1, 0, 0⟩)

/-! ## The state of an object the caller has open -/

def stateWritten : Both := ReadCover.stateWritten [wr (par "x")]

#eval expectEq "a state's word written by a call, under `writes(x)`"
  (ofStep stateWritten 0 true) (some ⟨1, 1, 1, 1⟩)
#eval expectEq "a state's word written by a call, under `reads(x)` and under an empty row"
  ([[ent .reads "x" []], []].map fun row => ofStep stateWritten 0 true (some row))
  [some ⟨1, 1, 0, 0⟩, some ⟨1, 1, 0, 0⟩]

/-! ## A guard's reads -/

/-- The test that makes the reads of a row, in order, and then holds. -/
def testOf : Row Pt → Test
  | .read p k => .read p fun h => testOf (k h)
  | .finish _ => .result true
  | _ => .outside "a guard that does more than read"

/-- `f1(cell, r, i) reads(r[i])`, whose guard reads `v^` and `r^[i]`. The lowering
gives a guard only places in the state it opens, so the statement's row is given
here, its test the lowering's own row for a read of `r^[i]`. -/
def guarded : Both :=
  let x := ReadCover.guardedElement [rd (par "r" [.index "i"])]
  let begins : Row Pt → Row Pt := fun
    | .read q _ => .read q fun hv =>
      match q.root, hv with
      | .binding act _, .owned (.handle o) =>
        let element := resolveRow ((x.low.prog[1]?).getD {}) act (via "r" [.index "Ring<u64>" (.at 100)]) fun sel =>
          onePlace sel fun p => .read p fun _ => .finish (.goto (1, 1))
        .write (Place.binding act "v") (.ref ⟨.state o, []⟩)
          (.finish (.atomicBegin o { test := fun _ => .read ⟨.state o, []⟩ fun _ => testOf element } (1, 1)))
      | _, _ => .outside "no handle"
    | _ => .outside "the statement does not begin with its handle"
  { x with low := { x.low with patch := [((1, 0), begins)] } }

#eval expectEq "a guard that reads a ring's element: the run"
  (guarded.failures, (checkRun guarded.low).findings.take 3) ([], [])

#eval expectEq "a guard's read of a ring's element under `reads(r[i])`" (ofGuard guarded) (some ⟨3, 3, 3, 1⟩)
#eval expectEq "a guard's read of a ring's element under an empty row"
  (ofGuard guarded (row := some [])) (some ⟨3, 3, 0, 0⟩)
/- The row that begins the statement makes none of these reads. -/
#eval expectEq "the row that begins the statement" ((ofStep guarded).map (·.passed)) (some 0)

end RowCuts
