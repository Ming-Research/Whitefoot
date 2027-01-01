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
    let names := (c.state.facts.flatMap fun f => match f.stated with
      | .range _ => f.stated.names
      | _ => []).eraseDups.filter (!c.typed.contains ·)
    let changed := names.map fun x =>
      (x, ObligationProblem.derivesValues c.state (x :: c.typed) c.prems c.goal c.held c.made)
    throw (IO.userError s!"{label} typed {c.typed}, adding one fact root {reprStr changed}")

private def initial := base [inside, inverse]
#eval retained "entry" initial inverse
private def written := initial.applyAll [.write "ws" [.index "vi", .field "lo"] (.value "one") "ws0"]
#eval retained "inner bound" written inside
#guard ObligationProblem.derives written (owed (h (h (.name "k"))))
#eval retained "plain write" written inverse
#eval retained "branch" (beside 1 initial) inverse
#eval retained "instance" (beside 1 initial) (back)

end KeptFactsCornersTesting.Ranges
