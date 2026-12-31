import Fixtures.MemberClauseChecks

namespace MemberClauses

-- Keep the mismatched divisors independent of edits to the other cases.
#eval show IO Unit from do
  let faults := remainder false
  unless faults.isEmpty do throw <| IO.userError ("\n".intercalate faults)

end MemberClauses
