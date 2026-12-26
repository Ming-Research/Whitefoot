import Fixtures.ReadCover
import Whitefoot.Realize

/-!
# What a row entry reaches [EFF-2]

`CallRowComposes` puts each access of a step under a place an entry of the
function's row reaches in the store the access is made in
(`OverlapAt.reached`). The words a position reads belong to it for a read: of
a ring read through `reads(r[i])` two of the three reads are at them.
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

/-! ## A program whose row names one element -/

/-- Of the accesses the callee's first step makes in the caller's `w`: how many there
are, how many lie under a place a row entry's path names in the store before
the step, and how many under one it reaches where the access is made, with the
reach of a read and with that of a write. -/
def covered (x : Both) : Option (Nat × Nat × Nat × Nat) := do
  let (m, f, result) ← stepAt x.low (1, 0)
  let .ok _ evs _ := result | none
  let g ← x.prog.fn? (fnName 1)
  let val := valOf (stepVals x.low m []) f.act
  let o := x.states (fnName 1) (x.map.node 1 0)
  let none' : Nat × String → Option Sel := fun _ => none
  let paths : List CodePath := g.boundary.row.map fun e => ⟨.refParam e.root, e.steps⟩
  let accs := RowEvent.accesses evs
  let outside := (List.range accs.length).filterMap fun n =>
    (accs[n]?).bind fun a => if a.place.root == .binding ([], 0) "w" then some (n, a) else none
  let named := outside.filter fun (_, a) => paths.any fun p =>
    (o.places val m.store f.act none' p).any (·.covers a.place)
  let reach := fun (write : Bool) => outside.filter fun (n, a) =>
    (stepStoreBefore x.low m n).any fun now => paths.any fun p => (o.reached write p).any fun l =>
      (((l.select o.tc val (formationStore m.store now f.act l.root) f.act none').map Sel.places).getD []).any
        (·.covers a.place)
  return (outside.length, named.length, (reach false).length, (reach true).length)

/- Both chapters accept the program and its run realizes it (`ReadCover`). Its
row's own places cover the element alone, and so does the reach of a write. -/
#eval expectEq "the reads of one element under `reads(r[i])`" (covered ReadCover.ringElement) (some (3, 1, 3, 1))

end CallRowCover
