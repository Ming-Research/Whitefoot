import Fixtures.SerialShared

/-!
# Rows between two adjacent levels

Scripts whose member's row reads its copy and steps on an object. Each guard
decides the parts of `NestingLevels.lean` at every pair.
-/

namespace Probe.SerialRows

open Kernel Probe Probe.Concurrency Probe.ConcurrencyPremises Probe.ConcurrencyCounterexamples
  Probe.ConcurrencyLemmas Probe.MemberSteps Probe.NestingLevels Probe.SerialShared

/-- The first member adds 1 to the cell and creates an object with the walk
`walk` gives of the value it read, releases it and returns. -/
def createsBy (walk : Held → Owned → List ObjId) : Script := besideCell
  [ fun a => .read (v a "c") fun c =>
      match c with
      | .ref p _ => .read p fun x =>
          match x with
          | .owned w => .write p (.owned (addCodes w (u8 1)))
              (.finish (.create .frozen (walk x) (u8 7) (v a "h") (1, 1)))
          | _ => .outside "not a value"
      | _ => .outside "not a reference",
    fun a => .finish (.scopeExit [] [(v a "h", Owned.handles)] (1, 2)),
    fun _ => .finish (.ret []) ]

/-- The walk follows from the value read: from 0 the handles in order, and from
any other value in the other order. -/
def walkByCell : Script :=
  createsBy fun x => if x == .owned (u8 0) then Owned.handles else fun w => w.handles.reverse

def oneWalk : Script := createsBy fun _ => Owned.handles

#guard [walkByCell, oneWalk].all fun c => choiceHoldsB addJudges cellSites c takeAll
#guard [walkByCell, oneWalk].all fun c =>
  (contributed c (u8 0)).map (·.1) == (contributed c (u8 5)).map (·.1) &&
    (contributed c (u8 0)).map (·.2) == some (true, some (renderHeld (.owned (u8 1)))) &&
    (contributed c (u8 5)).map (·.2) == some (true, some (renderHeld (.owned (u8 6))))
#guard partsHold oneWalk takeAll 0 [.rows, .calls, .owed, .launch, .join]
-- The object the member creates has one walk above and another below.
#guard match levelReport walkByCell takeAll 0 with
  | .ok _ => false
  | .error e => (e.splitOn "rows not matched").length == 2

end Probe.SerialRows
