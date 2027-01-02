import Fixtures.MemberPayloadShapesTesting

/-! # Which variant each payload step of a member asks [PAR-1, REF-1]

[REF-1] asks each payload step of a place for its own variant, of the enum before that step,
and [OP-4] asks each subscript for its own bound. So one place may owe several, and a member
that proves one of them still owes the others. `siteFaults` is asked act by act, and what it
gives is named here by its variants, not by the statement alone. -/

namespace MemberPayloadFaults

open Kernel Kernel.ReadProgram MemberPayloadShapes

/-- The variant a fault asks for, or what else it is. -/
def asked : SiteFault → String
  | .obligation (.entails [] (.rel (.isV _ false v))) => v
  | .obligation _ => "a bound"
  | .noState => "no state"
  | _ => "unread"

/-- What the acts of the edges from one statement owe, with the member's states or with none. -/
def faultsAt (p : SourceProgram) (m : SoloMember) (pos : SPos) (known : Bool := true) :
    Except String (List String) := do
  let ⟨b, prm, f, c⟩ ← memberOf p m
  let derive := siteDerivationFor b.source c
  return ((siteEdges c (siteStatesOf c derive)).filter fun e => e.1.fn == f.name && e.1.pos == pos).flatMap
    fun (_, st, acts) =>
      (siteFaults (siteStateParams b.source prm) derive (if known then st else none) acts).map asked

def expect (what : String) (member : SoloMember) (pos : SPos) (faults : List String) (known : Bool := true) :
    IO Unit := do
  let some c := cases.find? (·.what == what) | throw <| IO.userError s!"no case {what}"
  match faultsAt c.program member pos known with
  | .ok got => unless got == faults do throw <| IO.userError s!"{what}, {repr member}: {got} for {faults}"
  | .error why => throw <| IO.userError why

-- Neither step is proved, then the outer alone, then both.
#eval expect "a payload in a payload" (.statement [0] [2]) [2] ["Full", "Taken"]
#eval expect "a payload in a payload" (.statement [1] [2]) [2] ["Taken"]
#eval expect "a payload in a payload" (.statement [2] [2]) [2] []
-- The subscript's bound is proved by the statement before the `match`.
#eval expect "an element of a payload" (.statement [0] [2]) [2] ["a bound", "On"]
#eval expect "an element of a payload" (.statement [1] [2]) [2] ["On"]
#eval expect "an element of a payload" (.statement [2] [2]) [2] []
-- The bound holds from the start, so the element's variant is all it owes.
#eval expect "a payload of an element" (.statement [0] [1]) [1] ["Taken"]
#eval expect "a payload of a reference parameter" (.statement [0] [1]) [1] ["Taken"]
-- A place with a payload step and no subscript still owes where the member has no state.
#eval expect "a payload of a reference parameter" (.statement [1] [1]) [1] ["no state"] false
#eval expect "a write of a payload" (.statement [1] [1]) [1] ["no state"] false
#eval expect "a reference to a payload" (.statement [1] [1]) [1] ["no state"] false

end MemberPayloadFaults
