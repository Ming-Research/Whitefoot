import Whitefoot.ReadProgram.Parallel.Defs
import Fixtures.ProgramSource

/-! # The variant of a payload step in a member's own state [PAR-1, REF-1]

A payload step needs the variant of the enum before it. As a subscript's bound, it is asked
in the state the member has by itself: what the member's own `match` says counts, and what an
earlier member's says does not. -/

namespace MemberPayloads

open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures

def program (body : String) : SourceProgram :=
  bundle ("enum Choice {\n  Missing();\n  Taken(amount: u64, spare: u64);\n}\n\n" ++
    "fn of(c: Choice) -> result: u64 pure {\n" ++ body ++ "  return 0_u64;\n}\n\n" ++
    "fn main() -> result: unit pure {\n  let c = Taken(amount: 1_u64, spare: 2_u64);\n  let r = of(c: c);\n" ++
    "  return unit;\n}\n")

/-- The second statement reads a payload in the arm of its own `match`. -/
def ownArm : String := "  let z = 0_u64;
  match c {
    Missing() => {
    }
    Taken(..) => {
      let k = c.Taken.amount;
    }
  }
"

/-- The first statement leaves no other variant, and the second reads a payload. -/
def earlierArm : String := "  match c {
    Missing() => {
      return 1_u64;
    }
    Taken(..) => {
    }
  }
  let x = c.Taken.spare;
"

/-- At the selected point a single failure must identify the read's missing variant. -/
def missingTaken (bound : Option Term) (faults : List SiteFault) : Bool :=
  match bound, faults with
  | some expected, [.obligation (.entails [] (.rel (.isV actual false "Taken")))] =>
    expected.beq actual
  | _, _ => false

private def variantFault (v : String) : SiteFault :=
  .obligation (.entails [] (.rel (.isV (.name "c") false v)))

#guard missingTaken (some (.name "c")) [variantFault "Taken"]
#guard !missingTaken (some (.name "c")) [variantFault "Missing"]
#guard !missingTaken (some (.name "other")) [variantFault "Taken"]
#guard !missingTaken none [.unread "the enum"]
#guard !missingTaken none [.noState]

/-- Check the read at its own action ordinal, before formatting any faults.
The same action alone also exercises the absent-state branch. -/
def checkRead (body : String) (m : SoloMember) (field : String) (fault : Bool) : IO Unit := do
  let b := builtOf given (program body)
  let prm := rowInputs b (outerOf b) (selectedOf b)
  let some f := b.source.fns.find? (·.name != "main") | throw <| IO.userError "no function"
  let c := soloCode prm b.source f [m]
  let sp := siteStateParams b.source prm
  let derive := siteDerivationFor b.source c
  let edges := (siteEdges c (siteStatesOf c derive)).filter fun e => m.holds f.name e.1
  let mut count := 0
  for (p, start, acts) in edges do
    let faults := siteFaults sp derive start acts
    let mut selected := false
    for (a, i) in acts.zipIdx do
      let some path := a.place? | continue
      for (step, k) in path.path.zipIdx do
        let .payload variant name := step | continue
        unless variant == "Taken" && name == field && p.phase == 0 &&
            (!fault || p.pos == [1]) && (a matches .read ..) do
          throw <| IO.userError s!"unexpected payload {variant}.{name} at {p.pos}, phase {p.phase}"
        let some st := start | throw <| IO.userError "no member state"
        let cut := siteActs st (path.settled k (acts.take i))
        let some (view, enum, _) := cut.bindPlace { path with path := path.path.take k }
          | throw <| IO.userError "unbound enum"
        let goal := Obligation.entails [] (.rel (.isV enum false variant))
        unless derive view goal == !fault && missingTaken (some enum) faults == fault do
          throw <| IO.userError s!"unexpected variant judgment at {p.pos}, action {i}"
        unless path.path == [.payload variant name] && (siteFaults sp derive none [a] matches [.noState]) do
          throw <| IO.userError "payload alone needs a state"
        selected := true
        count := count + 1
    unless (fault && selected) || faults.isEmpty do
      throw <| IO.userError s!"other fault at {p.pos}"
  let owed := m.unproved prm b.source f c
  unless count == 1 && owed == (if fault then ["an obligation at [1], phase 0"] else []) do
    throw <| IO.userError s!"{field}: {owed}, {count} payload steps"

#eval show IO Unit from do
  checkRead ownArm (.statement [0] [1]) "amount" false
  checkRead earlierArm (.statement [0] [1]) "spare" true
  checkRead earlierArm (.statement [1] [1]) "spare" false

end MemberPayloads
