import Fixtures.FactsProbeBase

/-! A part of measurement 4 (`FactsProbeBase.lean`), not a check: what the machine and the symbolic code give natively, and the states at the points the prediction names. -/

namespace FactsProbe

open Kernel

#eval stamp "FactsProbeNative begins"

#eval stamp s!"natively: {countFirst firstCaseCode 40 (Machine.start firstCaseCode)} machines; problems: first case {(problemsFirst firstCaseCode).length}, guarded variant {(problemsFirst guardedDivisionCode).map fun p => s!"{p.point.fn} {p.point.pos} {p.point.phase}: {p.text}"}; states {(statesOf firstCaseSym firstCaseDerives).length}"

#eval stamp (stateText firstCaseSym { fn := "main", pos := [1], tag := "header" })
#eval stamp (stateText firstCaseSym (ptAt "main" [1] 2))
#eval stamp (stateText firstCaseSym (ptAt "main" [1, 0, 0]))
#eval stamp (stateText firstCaseSym (ptAt "main" [1, 0, 1]))
#eval stamp (stateText firstCaseSym (ptAt "main" [1, 0, 2]))
#eval stamp (stateText firstCaseSym (ptAt "main" [1, 0, 2, 0, 0]))
#eval stamp (stateText firstCaseSym (ptAt "main" [1, 0, 2] 7))
#eval stamp (stateText firstCaseSym (ptAt "main" [1, 0, 2] 8))
#eval stamp (stateText firstCaseSym (ptAt "main" [1, 0, 1] 5))
#eval stamp (stateText firstCaseSym (ptAt "main" [1, 0, 1] 6))
#eval stamp (stateText firstCaseSym (ptAt "main" [2]))
#eval stamp (stateText firstCaseSym (ptAt "wait_until_set" [0, 0, 0]))
#eval stamp (stateText firstCaseSym (ptAt "wait_until_set" [0] 7))
#eval stamp (stateText firstCaseSym (ptAt "wait_until_set" [0] 8))

/-- The guarded variant's symbolic code. -/
def guardedSym : SrcCode firstCaseStateSetting := (specOf guardedDivisionCode.source).sym

/-- The unguarded variant's symbolic code. -/
def unguardedSym : SrcCode firstCaseStateSetting := (specOf unguardedDivisionCode.source).sym

#eval stamp s!"guarded division's state at the block: {stateText guardedSym (ptAt "wait_until_set" [0, 0, 0])}"
#eval stamp s!"guarded division's state after the set: {stateText guardedSym (ptAt "wait_until_set" [0] 7)}"
#eval stamp s!"unguarded division's state at the block: {stateText unguardedSym (ptAt "wait_until_set" [0, 0, 0])}"
#eval stamp s!"guarded division's edge into the end: {((guardedSym.table.lookup (ptAt "wait_until_set" [0] 7)).map fun i => match i with
  | .step p acts => s!"{repr p} {acts.map actText}"
  | _ => "not a step").getD "none"}"
#eval stamp s!"guarded division's native problems along every step of the first strand: {(problemsFirst guardedDivisionCode).length}; unguarded: {(problemsFirst unguardedDivisionCode).map fun p => s!"{p.point.pos} {p.point.phase} {p.text}"}"

#eval stamp "FactsProbeNative ends"

end FactsProbe
