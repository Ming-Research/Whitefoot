import Whitefoot.FirstCase

/-!
# What the kernel evaluates of the first case

The statements of `FirstCase.lean` name one code, `firstCaseCode`, whose
rows read each statement position's data off the literal derivation tree
(`posInfo`), with no hash map, and views read from the same source. These
theorems check, by the kernel's own evaluation and no native code, that the
views WAIT-3, SHARE-1 and SHARE-2 judge are what a proof about this program
can compute: the first case's give no rejection and hold one starting call,
and the refused case's starting call is refused by WAIT-3
(`tests/conformance/cases/wait3-neg-callee-does-not-wait.wf`).
-/

namespace Kernel

/-- Chapter 12's judgments give the first case no rejection. -/
theorem firstCase_views_pass :
    sourceRejections firstCaseParams firstCaseSource firstCaseTyping = [] := by
  decide +kernel

/-- The first case holds one starting call, bound by a binding statement. -/
theorem firstCase_one_start :
    (startingCallsOf firstCaseParams firstCaseSource firstCaseTyping).map (·.place) = [.bindingRhs] := by
  decide +kernel

/-- The case whose callee does not wait is refused, by WAIT-3 alone. -/
theorem refusedCase_views_reject :
    (sourceRejections firstCaseParams refusedCaseSource firstCaseTyping).map (·.rule) = ["WAIT-3"] := by
  decide +kernel

end Kernel
