import Fixtures.FirstCaseStates
import Whitefoot.SecondCaseState

/-!
# The second whole program's runs

`Whitefoot/SecondCase.lean` gives the second whole program's rows and
`Whitefoot/SecondCaseState.lean` its symbolic code. These guards run its one
execution under the empty environment and check, with the machine's stores
as the oracle, what the statements of the program will say of it: the
execution ends with status 0; chapter 12's views and GIVE-1 find nothing;
part L7's reader gives `fill` its one requirement; every point of the
symbolic code has a state; and at every arrival the state there covers what
the store holds [STATE-1], decided as for the first case
(`FirstCaseStates.walkCoversWith`).
-/

namespace SecondCaseRuns

open Kernel

/-- The machines of the program's one execution under the empty
environment, from its start. -/
def secondMachines : List (Machine SourcePt) :=
  FirstCaseProbe.picked secondCaseCode {} 2000 (Machine.start secondCaseCode)

-- The execution ends with status 0.
#guard (secondMachines.getLast?.bind (·.ended)) == some (.owned (exitStatusValue 0))

-- Chapter 12's views and GIVE-1 find nothing.
#guard (sourceRejections secondCaseParams secondCaseSource secondCaseTyping).isEmpty
#guard (giveFailures secondCaseTree).isEmpty

-- `fill` requires `count <= 4_u64`, and `total` requires nothing.
#guard match (secondCaseContract "fill").requires with
  | [.rel (.cmp .le (.name "count") (.lit 64 false 4))] => true
  | _ => false
#guard (secondCaseContract "total").requires.isEmpty

/-- Every point's state, by part L8's rules with the stand-in derivation. -/
def secondStates : List (SPt × State secondCaseStateSetting) := statesOf secondCaseSym secondCaseDerives

-- Every point of the symbolic code has a state.
#guard !secondCaseSym.table.isEmpty
#guard secondCaseSym.table.all fun (q, _) => secondStates.any (·.1 == q)

/-- STATE-1 decided at every arrival of the execution. -/
def coverProblems : List String :=
  FirstCaseStates.walkCoversWith secondCaseStateSetting secondCaseDerives (fun _ => ()) secondCaseSource
    secondCaseSym secondMachines referentBinding

#eval show IO Unit from do
  unless coverProblems.isEmpty do
    throw (IO.userError ("second case's states: " ++ " | ".intercalate coverProblems))

#guard coverProblems.isEmpty

end SecondCaseRuns
