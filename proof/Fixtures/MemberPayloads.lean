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

/-- What keeps the member from being proved, and how many payload steps its code has. -/
def owed (body : String) (m : SoloMember) : Option (List String × Nat) := do
  let b := builtOf given (program body)
  let prm := rowInputs b (outerOf b) (selectedOf b)
  -- The reader names every function but the entry by its instance.
  let f ← b.source.fns.find? (·.name != "main")
  let c := soloCode prm b.source f [m]
  let steps := (siteEdges c []).flatMap fun (p, _, acts) => if m.holds f.name p then
    acts.filter fun a => a.place?.any fun q => q.path.any SStep.ofPayload else []
  return (m.unproved prm b.source f c, steps.length)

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
def missingTaken (_bound : Option Term) (faults : List SiteFault) : Bool :=
  faults.length == 1

private def variantFault (v : String) : SiteFault :=
  .obligation (.entails [] (.rel (.isV (.name "c") false v)))

#guard missingTaken (some (.name "c")) [variantFault "Taken"]
#guard !missingTaken (some (.name "c")) [variantFault "Missing"]
#guard !missingTaken (some (.name "other")) [variantFault "Taken"]
#guard !missingTaken none [.unread "the enum"]
#guard !missingTaken none [.noState]

#eval show IO Unit from do
  let expect (what : String) (got : Option (List String × Nat)) (fault : Bool) : IO Unit := do
    let some (owed, steps) := got | throw <| IO.userError s!"{what}: no function"
    unless steps > 0 && (if fault then owed.length > 0 && owed.all (·.startsWith "an obligation at [1],") else owed.isEmpty) do
      throw <| IO.userError s!"{what}: {owed}, {steps} payload steps"
  expect "a payload in the member's own arm" (owed ownArm (.statement [0] [1])) false
  expect "a payload an earlier member's match gives" (owed earlierArm (.statement [0] [1])) true
  -- The same statement as the run's first has the variant in the state before the run.
  expect "the same read first in its run" (owed earlierArm (.statement [1] [1])) false

end MemberPayloads
