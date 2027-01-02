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

/-- The read of a payload at `[1]` with the act that forms a reference to the same place, or
that reads a measure of it, in its stead. -/
def insteadOf (form : Bool) {src : Source} : Act (siteStateSetting src) → Act (siteStateSetting src)
  | .read n r p => if form then .form n r p (.owned .unit) none else .measureAt n r p "len"
  | .readThrough n r p => if form then .refPart n r p (.owned .unit) else .measureThrough n r p "len"
  | a => a

-- Every act that goes to the place owes its variant, whatever it does there [REF-1].
#eval show IO Unit from do
  let some c := cases.find? (·.what == "a payload of a reference parameter") | throw <| IO.userError "no case"
  for (m, known, expected) in [((.statement [0] [1] : SoloMember), true, ["Taken"]), (.statement [1] [1], true, []),
      (.statement [1] [1], false, ["no state"])] do
    for form in [true, false] do
      match memberOf c.program m with
      | .error why => throw <| IO.userError why
      | .ok ⟨b, prm, f, code⟩ =>
        let derive := siteDerivationFor b.source code
        let got := ((siteEdges code (siteStatesOf code derive)).filter fun e => e.1.fn == f.name && e.1.pos == [1]).flatMap
          fun (_, st, acts) => (siteFaults (siteStateParams b.source prm) derive (if known then st else none)
            (acts.map (insteadOf form))).map asked
        unless got == expected do throw <| IO.userError s!"{repr m}, forming {form}: {got} for {expected}"

end MemberPayloadFaults
