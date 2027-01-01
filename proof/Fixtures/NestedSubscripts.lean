import Fixtures.KeptFactsCornersTesting

/-! Changing lo leaves both hi reads in the inverse law intact [STATE-3].
Check the whole clause and the particular index that was written. -/

namespace KeptFactsCornersTesting.Ranges

open Kernel DerivedObligationsTesting

private def retained (label : String) (st : State StateProbe.stSetting) (g : Stated) : IO Unit := do
  let some c := ObligationProblem.prepareClauses st [] [] g | throw (IO.userError "preparation")
  let some p := ObligationProblem.problemOf c.state c.typed c.prems false c.goal c.held c.made
    | throw (IO.userError "translation")
  unless decide p.WellFormed do throw (IO.userError "formation")
  unless derived st g do
    throw (IO.userError s!"{label}: schemas (reads, conditions) {p.schemas.map fun s => (s.reads.length, s.cond.length)}, joins {p.joins.length}")

private def initial := base [inside, inverse]
#eval retained "entry" initial inverse
#eval retained "plain write" (initial.applyAll [.write "ws" [.index "vi", .field "lo"] (.value "one") "ws0"]) inverse
#eval retained "branch" (beside 1 initial) inverse
#eval retained "instance" (beside 1 initial) (back)

end KeptFactsCornersTesting.Ranges
