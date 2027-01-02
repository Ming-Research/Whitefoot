import Fixtures.HeaderInputsTesting
import Fixtures.MemberPayloadShapesTesting

/-! # A join whose inputs disagree on a fact is refused by the whole judgment [STATE-4]

Two inputs that give one name of a fact different bodies have no common state: a fact's name
stands for one fact. `HeaderInputsTesting.lean` asks that of two lists of facts. Here a code
with such a join is asked what acceptance (`unformedSteps`, `SrcCode.premiseProblems`) and a
member's judgment (`SoloMember.gaps`) ask. Beside each is the same code with the two facts
named apart, which neither refuses. -/

namespace JoinAgreement

open Kernel RelProbe StateProbe StateCounter

def point (i : Nat) : SPt := { fn := "f", pos := [i] }

/-- A branch on `c` whose arms, by `left` and `right`, name the fact each has, and their join. -/
def code (left right : String) : SrcCode cx :=
  { table := [(point 0, .entry (sigOf [("c", T.bool, false)])),
      (point 1, .step (point 0) [.read "test" "c" []]),
      (point 2, .step (point 1) [.branch "test" true left]), (point 3, .step (point 1) [.branch "test" false right]),
      (point 4, .join "J" (point 1) [(point 2, []), (point 3, [])]), (point 5, .step (point 4) [])]
    nexts := [], order := (List.range 6).map point, arrivals := [] }

def unformed (c : SrcCode cx) : List SPt := unformedSteps c never (statesOf c never)
def problems (c : SrcCode cx) : Nat := (c.premiseProblems never fun q => stateAt c never q).1.length

-- The join has a state in both, so the refusal is not for want of one.
#guard (stateAt (code "left" "left") never (point 4)).isSome && (stateAt (code "left" "right") never (point 4)).isSome
#guard unformed (code "left" "right") == [] && problems (code "left" "right") == 0
#guard unformed (code "left" "left") == [point 4] && problems (code "left" "left") == 1

/-! ## In a member read from its source -/

open Kernel.ReadProgram MemberPayloadShapes

/-- An iteration whose branches join before its last statement. -/
def joined : Case :=
  { what := "branches that join", head := "(i: u64) -> result: u64 pure"
    body := loop ["if i < 4_u64 {", "  let a = 1_u64;", "} else {", "  let b = 2_u64;", "}", "let k = 3_u64;"]
    owed := [(.iteration [0], [])] }

/-- Every branch's fact under one name. -/
def sameSite {σ : StateSetting} (acts : List (Act σ)) : List (Act σ) :=
  acts.map fun
    | .branch c truth _ => .branch c truth "one site"
    | a => a

def merged {σ : StateSetting} (c : SrcCode σ) : SrcCode σ :=
  { c with table := c.table.map fun (p, i) => (p, match i with
      | .step q acts => .step q (sameSite acts)
      | .join j q inputs => .join j q (inputs.map fun (q, acts) => (q, sameSite acts))
      | i => i) }

#eval show IO Unit from do
  let m : SoloMember := .iteration [0]
  match memberOf joined.program m with
  | .error why => throw <| IO.userError why
  | .ok ⟨b, prm, f, c⟩ =>
    let formed := m.unproved prm b.source f c
    let refused := (m.unproved prm b.source f (merged c)).filter (·.startsWith "a step that is not formed at [0, 0, 1]")
    unless formed.isEmpty && refused.length == 1 do
      throw <| IO.userError s!"as written {formed}, with one name for two facts {m.unproved prm b.source f (merged c)}"

end JoinAgreement
