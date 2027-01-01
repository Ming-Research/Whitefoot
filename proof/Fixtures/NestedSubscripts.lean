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
  let showRead := fun (r : Der.Read) =>
    (r.atom, r.ver, r.path.map fun step => match step with
      | .sel i => s!".{i}"
      | .sub a => s!"[{a.atoms}]")
  let showClause := fun (s : Der.Schema) =>
    (s.reads.map showRead, s.concls.map fun (l, ds) => (l.atoms, ds.map Der.Lit.atoms))
  let goal := match p.goal with
    | .clause s => [showClause s]
    | _ => []
  IO.println s!"{label} clauses {reprStr (p.schemas.map showClause)} goal {reprStr goal} global {reprStr (p.reads.map showRead)}"
  unless derived st g do
    throw (IO.userError s!"{label}: schemas (reads, conditions) {p.schemas.map fun s => (s.reads.length, s.cond.length)}, joins {p.joins.length}")

private def initial := base [inside, inverse]
#eval retained "entry" initial inverse
private def written := initial.applyAll [.write "ws" [.index "vi", .field "lo"] (.value "one") "ws0"]
#eval retained "inner bound" written inside
#guard ObligationProblem.derives written (owed (h (h (.name "k"))))
#eval retained "plain write" written inverse
#eval retained "branch" (beside 1 initial) inverse
#eval retained "instance" (beside 1 initial) (back)

end KeptFactsCornersTesting.Ranges
