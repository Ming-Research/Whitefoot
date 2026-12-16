import Fixtures.FactsProbeBase
import Whitefoot.FirstCasePredicted

/-! A part of measurement 4 (`FactsProbeBase.lean`), not a check: the prediction's checks natively, with the state at each check that fails. -/

namespace FactsProbe

open Kernel

/-- A side as text. -/
def sideText : Side → String
  | .const z => toString z
  | .value x => x
  | .content v => s!"*{v}"

/-- A comparison's name. -/
def cmpText : Cmp → String
  | .eq => "==" | .ne => "!=" | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="

/-- A node's kind as text. -/
def kindText (st : State firstCaseStateSetting) (x : String) : String :=
  match st.node? x with
  | some ⟨_, .val (.lit _), _⟩ => "lit"
  | some ⟨_, .val (.read u p), _⟩ => s!"read {u} {p.length}"
  | some ⟨_, .val .own, _⟩ => "own"
  | some ⟨_, .val _, _⟩ => "val"
  | some ⟨_, .ver (.value v), _⟩ => s!"value {v}"
  | some ⟨_, .ver (.write o p w), _⟩ => s!"write {o} {p.length} {match w with | .value v => v | _ => "-"}"
  | some ⟨_, .ver (.cond c ch o), _⟩ => s!"cond {c.length} {ch} {o}"
  | some ⟨_, .ver .base, _⟩ => "base"
  | some ⟨_, .ver _, _⟩ => "ver"
  | none => "none"

/-- The state at a point as text: the roots a check reads, with their
versions' kinds, and the facts that compare two sides. -/
def stateDump (c : SrcCode firstCaseStateSetting) (p : SourcePt) (roots : List String) : String :=
  match stateAt c firstCaseDerives (SPt.of p) with
  | none => s!"{p.fn} {p.pos} {p.phase}: no state"
  | some st =>
    let rs := roots.map fun r => s!"{r}={(st.rootVer r).map (kindText st)}->{(st.rootSide r).map sideText}"
    let fs := (st.facts.filterMap fun f => match f.stated with
      | .rel r => (st.cmpOf r).map fun (o, x, y) => s!"{f.id}:{sideText x} {cmpText o} {sideText y}"
      | _ => none).filter fun t => !(t.splitOn "type").length > 1
    s!"{p.fn} {p.pos} {p.phase}: {rs}; {fs}"

/-- Where each check reads, and the roots it reads. -/
def checkAt : String → Option (SourcePt × List String)
  | "header 0 <= index" => some (casePt "main" [1] 2, [predictedBinder, binderName "%upper" [1]])
  | "header index <= 1" => some (casePt "main" [1] 2, [predictedBinder, binderName "%upper" [1]])
  | "body entry index < 1" => some (casePt "main" [1, 0, 0], [predictedBinder])
  | "exit index >= 1" => some (casePt "main" [2], [predictedBinder])
  | "main's block value^ == 1" => some (casePt "main" [1, 0, 2] 7, [mainObjectRoot])
  | "child's entry value^ != 0" => some (casePt "wait_until_set" [0, 0, 0], [childObjectRoot])
  | "child's block value^ == 2" => some (casePt "wait_until_set" [0] 7, [childObjectRoot])
  | _ => none

/-- The names of the checks a code fails. -/
def failing (c : SrcCode firstCaseStateSetting) : List String :=
  ((predictedChecks c).filter (!·.2)).map (·.1)

#eval report s!"first case fails {failing firstCaseSym}"

#eval report (" | ".intercalate ((failing firstCaseSym).filterMap fun n =>
  (checkAt n).map fun (p, rs) => stateDump firstCaseSym p rs))

end FactsProbe
