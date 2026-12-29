import Fixtures.StateJudgments

/-! # Facts at a local invariant after a branch [REL-3, STATE-4] -/

namespace JoinPaths

open Kernel Fixture DeclaredPlaces StateJudgmentsProbe

def nested := include_str "JoinPaths/nested.wf"
def equal := include_str "JoinPaths/equal.wf"
def exits := include_str "JoinPaths/exits.wf"

def check (what text : String) (refused : Refusals := {}) : IO Unit := do
  let bad := (Judged.problems { what, text, refused }) ++ unfinished what text (paramsFor [])
  unless bad.isEmpty do throw (IO.userError ("\n".intercalate bad))

#eval check "nested" nested
#eval check "exits" exits
#eval check "equal" equal
#eval check "delayed" (equal.replace "  invariant low" "  let after = x;\n  invariant low")
#eval check "one arm" (nested.replace "1_u64 <= x" "2_u64 <= x") { invariant := 1 }

end JoinPaths
