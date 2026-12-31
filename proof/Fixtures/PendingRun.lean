import Fixtures.FiniteRun
import Fixtures.PendingRealizes
import Whitefoot.CallProof.SourceNaming
import Whitefoot.PremiseFormsProof

/-! # The execution of the pending case

The loop's iteration for index 0 launches `put` beside the assignment. The call
enters, and the assignment then runs to its member's end while `put` has made no
access through its parameter. -/

namespace MemberProbe.CopyCases.Pending

open Kernel DerivedSites

def env : Env := taking.unordered

/-- The strand that takes each step. Step 12 enters `put`, and steps 13 to 15
are the assignment's. -/
def who (k : Nat) : StrandId :=
  ([[], [0], [0], [1], [1], [], [], [], [], [], [2], [2], [2, 0], [2, 1], [2, 1], [2, 1]] : List StrandId).getD k []

def ms : Nat → Machine SourcePt := FiniteRun.run termCode env who

def calm (m : Machine SourcePt) : Bool := m.strands.all fun st =>
  match st.mode with
  | .atomic .. => false
  | _ => true

theorem taken : FiniteRun.along termCode env who (fun _ _ _ => true) 16 0 (Machine.start termCode) = true := by
  decide +kernel

theorem run_to : RunTo termCode env ms 16 := FiniteRun.run_to taken

/-- What holds of a machine on the way to the last. -/
def node (m : Machine SourcePt) : Bool :=
  rowsStayLocalAt termCode env m && readsNoInput termCode m && calm m && copyNamesAt termCode m

theorem led : FiniteRun.leads termCode env (ms 16).trace.toList node 40 (Machine.start termCode) = true := by
  decide +kernel

end MemberProbe.CopyCases.Pending
