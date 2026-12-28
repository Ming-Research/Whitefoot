import Fixtures.AccumulatedPlaces

/-! Run the permission and execution cases independently of the fixtures
that reuse their source and launch checks. -/

namespace AccumulatedPlaces

#eval show IO Unit from do
  let problems := accepted.filterMap Accepted.problem ++ refused.filterMap Refused.problem ++
    accepted.flatMap Accepted.runs ++
    (if binderChanged then [] else ["a temporary kept across a change of the loop binder"])
  unless problems.isEmpty do throw <| IO.userError ("\n".intercalate problems)

end AccumulatedPlaces
