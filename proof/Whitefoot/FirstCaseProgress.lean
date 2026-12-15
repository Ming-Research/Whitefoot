import Whitefoot.FirstCase
import Whitefoot.FairEnd

/-!
# The first case's progress

`FirstCaseProgress` (`FirstCase.lean`) holds of every fair execution of the
first concurrent case. This file shows that such an execution exists, so the
statement does not hold for want of one: the execution that gives each turn
to the first strand that can step reaches, within 40 turns, a machine at
which no strand steps (the kernel evaluates it, `decide +kernel`), and
`fair_firstSteps` (`FairEnd.lean`) makes it fair.
-/

namespace Kernel

/-- The machine the first case reaches in 40 turns, each given to the first
strand that can step, with every order open. -/
def firstCaseFairEnd : Machine SourcePt :=
  firstSteps firstCaseCode firstCaseEnv.unordered 40 (Machine.start firstCaseCode)

/-- No strand of that machine steps. -/
theorem firstCaseFairEnd_final :
    (firstCaseFairEnd.strands.all fun st =>
      (stepBy firstCaseCode firstCaseEnv.unordered firstCaseFairEnd st.id).isNone) = true := by
  decide +kernel

/-- The first case has a fair execution from its start with every order
open: the premise of `FirstCaseProgress` is met by at least one execution. -/
theorem firstCase_fair_exists :
    ∃ (ms : Nat → Machine SourcePt) (sched : Nat → StrandId),
      ms 0 = Machine.start firstCaseCode ∧ Fair firstCaseCode firstCaseEnv.unordered ms sched :=
  ⟨fun n => firstSteps firstCaseCode firstCaseEnv.unordered n (Machine.start firstCaseCode),
    fun n => firstStepper firstCaseCode firstCaseEnv.unordered
      (firstSteps firstCaseCode firstCaseEnv.unordered n (Machine.start firstCaseCode)),
    rfl,
    fair_firstSteps firstCaseCode firstCaseEnv.unordered (Machine.start firstCaseCode) 40
      (final_of_all_isNone firstCaseFairEnd_final)⟩

end Kernel
