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
  unless derived st g do throw (IO.userError s!"{label}: not derived")

private def initial := base [inside, inverse]
#eval retained "entry" initial inverse
private def written := initial.applyAll [.write "ws" [.index "vi", .field "lo"] (.value "one") "ws0"]
#eval retained "inner bound" written inside
#guard ObligationProblem.derives written (owed (h (h (.name "k"))))
#eval retained "plain write" written inverse
#eval retained "branch" (beside 1 initial) inverse
#eval retained "instance" (beside 1 initial) (back)

-- The bound alone does not imply the inverse. Writing hi can break it.
#guard !derived (beside 1 (base [inside])) (back)
#guard !derived (times 1 "ws" [.index "vi", .field "hi"] initial) inverse
#guard !ObligationProblem.derives (beside 1 (base [])) (owed (h (h (.name "k"))))

end KeptFactsCornersTesting.Ranges
