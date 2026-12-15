import Fixtures.FactsProbeBase
import Fixtures.FirstCaseStates
import Whitefoot.FirstCasePredicted

/-! A part of measurement 4 (`FactsProbeBase.lean`), not a check: the prediction's checks natively, on the first case's code and on the wrong codes, with the states at each check that fails. -/

namespace FactsProbe

open Kernel FirstCaseStates

/-- A side as text. -/
def sideText : Side → String
  | .const z => toString z
  | .value x => x
  | .content v => s!"*{v}"

/-- A comparison's name. -/
def cmpText : Cmp → String
  | .eq => "==" | .ne => "!=" | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="

/-- The state at a point as text: the roots a check reads and the facts that
compare two sides. -/
def stateDump (c : SrcCode firstCaseStateSetting) (p : SourcePt) (roots : List String) : String :=
  match stateAt c firstCaseDerives (SPt.of p) with
  | none => s!"{p.fn} {p.pos} {p.phase}: no state"
  | some st =>
    let rs := roots.map fun r => s!"{r}={(st.rootSide r).map sideText}"
    let fs := st.facts.filterMap fun f => match f.stated with
      | .rel r => (st.cmpOf r).map fun (o, x, y) => s!"{f.id}:{sideText x} {cmpText o} {sideText y}"
      | _ => none
    s!"{p.fn} {p.pos} {p.phase}: {rs}; {fs}"

/-- Where each check reads, and the roots it reads. -/
def checkAt : String → Option (SourcePt × List String)
  | "header 0 <= index" => some (casePt "main" [1] 2, [predictedBinder])
  | "header index <= 1" => some (casePt "main" [1] 2, [predictedBinder])
  | "body entry index < 1" => some (casePt "main" [1, 0, 0], [predictedBinder])
  | "exit index >= 1" => some (casePt "main" [2], [predictedBinder])
  | "main's block value^ == 1" => some (casePt "main" [1, 0, 2] 7, [mainObjectRoot])
  | "child's entry value^ != 0" => some (casePt "wait_until_set" [0, 0, 0], [childObjectRoot])
  | "child's block value^ == 2" => some (casePt "wait_until_set" [0] 7, [childObjectRoot])
  | _ => none

/-- The names of the checks a code fails. -/
def failing (c : SrcCode firstCaseStateSetting) : List String :=
  ((predictedChecks c).filter (!·.2)).map (·.1)

#eval report s!"first case fails {failing firstCaseSym}; result values {resultValues firstCaseSym}; unreached {(predictedPoints.filter fun p => !anyWithin firstCaseCode env0 (readyAt p) 40 (Machine.start firstCaseCode)).map fun p => s!"{p.fn} {p.pos} {p.phase}"}"

#eval report s!"noGuardBranch {failing noGuardBranch}; binderSwapped {failing binderSwapped}; noLeave {failing noLeave}; boundAtStart {failing boundAtStart}"

#eval report (" | ".intercalate ((failing firstCaseSym).filterMap fun n =>
  (checkAt n).map fun (p, rs) => stateDump firstCaseSym p rs))

/-- The guarded variant's symbolic code. -/
def guardedSym : SrcCode firstCaseStateSetting := (specOf guardedDivisionCode.source).sym

/-- An act as text. -/
def actText : Act firstCaseStateSetting → String
  | .lit n _ _ => s!"lit {n}"
  | .read n r p => s!"read {n} {r} {p.length}"
  | .row n r args _ => s!"row {n} {r} {args}"
  | .write r _ _ ver => s!"write {r} {ver}"
  | .through r _ _ ver => s!"through {r} {ver}"
  | .branch c t _ => s!"branch {c} {t}"
  | .atomic r ver _ _ => s!"atomic {r} {ver}"
  | .leave r => s!"leave {r}"
  | _ => "other"

#eval report s!"guarded: entry guard {(stateAt guardedSym firstCaseDerives (SPt.of (casePt "wait_until_set" [0, 0, 0]))).map (·.saysRoot childObjectRoot .ne 0)}; {stateDump guardedSym (casePt "wait_until_set" [0, 0, 0]) [childObjectRoot, binderName "value" [0, 0]]}"

#eval report s!"guarded edge: {((guardedSym.table.lookup (SPt.of (casePt "wait_until_set" [0] 7))).map fun i => match i with
  | .step p acts => s!"{repr p} {acts.map actText}"
  | _ => "not a step").getD "none"}"

end FactsProbe
