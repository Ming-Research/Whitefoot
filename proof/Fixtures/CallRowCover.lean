import Fixtures.ReadCover
import Whitefoot.Realize

/-!
# What a row entry reaches [EFF-2]

`CallRowComposes` puts each access of a step under a place an entry of the
function's row reaches in the store the access is made in
(`OverlapAt.reached`). The words a position reads belong to it for a read: of
a ring read through `reads(r[i])` two of the three reads are at them. An
access may be in the state of an object the caller opened (`PassedIn`).
-/

namespace CallRowCover

open Kernel OwnFixture OwnCounter ViewsFixture Probe.Calls

def ringAt (s : List (StepR T)) : RPlace T := via "r" s
def word (s : List (StepR T)) (w : Nat) : Loc T := .path (ringAt (s ++ [.measure w]))

/-! ## The words -/

#guard (Loc.path (ringAt [.index "Ring<u64>" 0])).positionReads cells ==
  [word [] Layout.head, word [] Layout.cap]
#guard (Loc.path (ringAt [.index "Slots<u64>" 0])).positionReads cells == []
-- Each level of a nested selection has its own.
#guard (Loc.path (ringAt [.index "Ring<u64>" 0, .field 1, .index "Ring<u64>" 1])).positionReads cells ==
  [word [] Layout.head, word [] Layout.cap,
    word [.index "Ring<u64>" 0, .field 1] Layout.head, word [.index "Ring<u64>" 0, .field 1] Layout.cap]
#guard (Loc.path (ringAt [.segment "Ring<u64>" 0])).positionReads cells == [word [] Layout.bounds]
#guard (Loc.path (ringAt [.segAll "Ring<u64>"])).positionReads cells == [word [] Layout.cap]
#guard (Loc.path (ringAt [.part "Slots<u64>" .last])).positionReads cells ==
  [word [] Layout.head, word [] Layout.cap]
-- A length has the element total beside it, only as the last step; no other
-- word and no field has any.
#guard (Loc.path (ringAt [.measure Layout.len])).positionReads cells == [word [] Layout.cap]
#guard (Loc.path (ringAt [.measure Layout.head])).positionReads cells == []
#guard (Loc.path (ringAt [.field 0])).positionReads cells == []
-- A cover's suffix reads below its target, its anchor from the root.
#guard (Loc.cover (ringAt [.index "Ring<u64>" 0]) (3, "cur") [.index "Ring<u64>" 1] false).positionReads cells ==
  [word [] Layout.head, word [] Layout.cap,
    .cover (ringAt [.index "Ring<u64>" 0]) (3, "cur") [.measure Layout.head] false,
    .cover (ringAt [.index "Ring<u64>" 0]) (3, "cur") [.measure Layout.cap] false]

/-! ## Programs whose rows name one element, and the state of an object -/

/-- The program with no entry in the row of `f1`. -/
def noRow (x : Both) : Both :=
  { x with prog := x.prog.map fun f =>
      if f.name == fnName 1 then { f with boundary := { f.boundary with row := [] } } else f }

/-- Of the reads, or the writes, the function `f1` makes at its first node at
places it was passed (`PassedIn`), as `CallRowComposes` asks it: how many there
are, how many lie under a place a row entry's path names in the store before
the step, a write's a `writes` entry, and how many under one it reaches where
the access is made, with the reach of a read and with that of a write. -/
def covered (x : Both) (writes : Bool := false) : Option (Nat × Nat × Nat × Nat) := do
  let m := (checkFrom x.tc {} x.low (· == (1, 0)) 400 (Machine.start x.low) [] [] [] [] []).machine
  let (st, f) ← rootFrame m
  guard (f.point == (1, 0))
  let .ok _ evs _ := execRow st.reach (x.low.rowAt f.point f.act) m.store [] | none
  let g ← x.prog.fn? (fnName 1)
  let val := valOf (stepVals x.low m [] x.tc) f.act
  let o := x.states (fnName 1) (x.map.node 1 0)
  let none' : Nat × String → Option Sel := fun _ => none
  let paths : List CodePath := (g.boundary.row.filter fun e => !writes || e.cat == .writes).map fun e =>
    ⟨.refParam e.root, e.steps⟩
  let accs := RowEvent.accesses evs
  let passed : Store → Place → Bool := fun now q => match q.root with
    | .binding act _ => act != f.act
    | .state s => !o.openedNames.any fun x => (now.root? (.binding f.act x)).bind Held.targets == some [⟨.state s, []⟩]
    | _ => false
  let outside : List (Nat × Access) := (List.range accs.length).filterMap fun n =>
    (accs[n]?).bind fun a => (rowStoreBefore x.low m st f n).bind fun now =>
      if a.writes == writes && passed now a.place then some (n, a) else none
  let named := outside.filter fun (_, a) => paths.any fun p =>
    (o.places val m.store f.act none' p).any (·.covers a.place)
  let reach := fun (write : Bool) => outside.filter fun (n, a) =>
    (rowStoreBefore x.low m st f n).any fun now => paths.any fun p => (o.reached write p).any fun l =>
      (((l.select o.tc val (formationStore m.store now f.act l.root) f.act none').map (Sel.accessed write)).getD []).any
        (·.covers a.place)
  return (outside.length, named.length, (reach false).length, (reach true).length)

/- Both chapters accept the program and its run realizes it (`ReadCover`). Its
row's own places cover the element alone, and so does the reach of a write. -/
#eval expectEq "the reads of one element under `reads(r[i])`" (covered ReadCover.ringElement) (some (3, 1, 3, 1))

/- A callee's write in the state its caller opened is at a place it was passed,
in no activation's storage, and lies under its row's `writes(x)`. -/
#eval expectEq "the write of a state its caller opened, under `writes(x)`"
  (covered (ReadCover.stateWritten [wr (par "x")]) true) (some (1, 1, 1, 1))
/- The same body under a row without the entry: the write is under none. -/
#eval expectEq "the write of a state its caller opened, under an empty row"
  (covered (noRow (ReadCover.stateWritten [wr (par "x")])) true) (some (1, 0, 0, 0))

end CallRowCover
