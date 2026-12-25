import Fixtures.DescribeCounterexamples

/-!
# The input a join took, over two rounds of a loop

`JoinsTake.took` (`Whitefoot/DescribeStatements.lean`) says that the last
arrival of a way to a machine's arrival took what the machine's record says.
The way may start at any earlier run of the activation (`Traced.later`), and
`Settles` compares the entry store, the places and the store, not what the
joins took. In this program the join takes its first input in the loop's first
round and its second in the next, while everything the state at the statement
after the assignment reads is the same in both. The run that stands there in
the first round, with no transfer after it, therefore settles into the
arrival of the second round, whose record differs (#1913).
-/

namespace JoinRecords

open Kernel DescribeCounterexamples

def choosing : Source := mainWith [
  "  let n = 0_u64;",
  "  loop {",
  "    if n == 0_u64 {",
  "      let x = 1_u64;",
  "    } else {",
  "      let y = 1_u64;",
  "    }",
  "    set n = 1_u64;",
  "    let z = n;",
  "  }"]

/-- The point of `let z = n;`. -/
def after : SourcePt := { fn := "main", pos := [1, 0, 2] }

def joinNames : List String := (ReturnedOperationsProbe.sym choosing).joins.map (·.2)

def atAfter : List (ArrivalAt firstCaseStateSetting) :=
  ((arrivals choosing).filter (·.1 == after.pos)).map (·.2)

/-- What an arrival holds at each root of the state there. -/
def seen (a : ArrivalAt firstCaseStateSetting) : List (String × Option Place × Option Held) :=
  ((stateAt (ReturnedOperationsProbe.sym choosing) firstCaseDerives (SPt.of after)).map fun st =>
    st.roots.map fun r => (r.1, a.place r.1, (a.place r.1).bind a.store.get?)).getD []

/-- Whether two arrivals hold the same at every root of the state. -/
def alike (a b : ArrivalAt firstCaseStateSetting) : Bool :=
  !(seen a).isEmpty && (seen a).length == (seen b).length &&
    ((seen a).zip (seen b)).all fun ((r, p, h), (r', p', h')) => r == r' && p == p' && h.isSome && sameHeld h h'

-- The state is alike in the first two rounds, and the join took another input.
#guard joinNames.length == 1
#guard
  match atAfter with
  | a :: b :: _ => alike a b && joinNames.map a.took == [some 0] && joinNames.map b.took == [some 1]
  | _ => false

-- Nothing the symbolic code leaves out explains the difference.
#guard ReturnedOperationsProbe.flow choosing == []
#guard sharedInputs (ReturnedOperationsProbe.sym choosing) == []

end JoinRecords
