module

import all Init.Data.String.Defs
import all Init.Data.Repr
import all Init.Data.ToString.Extra
public import Whitefoot.FirstCase

/-!
# What the kernel evaluates of the first case

The statements of `FirstCase.lean` name one code, `firstCaseCode`, whose
rows read each statement position's data off the literal derivation tree
(`posInfo`), with no hash map, and views read from the same source. These
theorems check, by the kernel's own evaluation and no native code, that the
views WAIT-3, SHARE-1 and SHARE-2 judge are what a proof about this program
can compute: the first case's give no rejection and hold one starting call,
and the refused case's starting call is refused by WAIT-3
(`tests/conformance/cases/wait3-neg-callee-does-not-wait.wf`); and that the
row at the starting call and the machine's first steps from the start are
too. `FirstCaseProof/` proves from these and from the kernel's checks of the
literal records that both programs derive their trees and that the first
case is accepted (`FirstCaseProof/Parses.lean`), and where the first case's
join is (`FirstCaseProof/Joins.lean`).
-/

@[expose] public section


namespace Kernel

/-- What the row at the first case's starting call ends with once it has
consumed the moved handle: the binding a started context's result goes to. -/
def firstCaseStartDest : Option (Option Place) :=
  match Code.rowAt firstCaseCode ({ fn := "main", pos := [1, 0, 1] } : SourcePt) ([], 0) with
  | .consume _ k _ =>
    match k (.owned (.handle ([], 0))) with
    | .finish (.start _ _ dest _ _) => some dest
    | _ => none
  | _ => none

/-- The machine after at most `n` steps as `run` picks them. -/
def firstCaseAfter : Nat → Machine SourcePt → Machine SourcePt
  | 0, m => m
  | n + 1, m =>
    match pick firstCaseCode firstCaseEnv m with
    | some m' => firstCaseAfter n m'
    | none => m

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

/-- The row at the starting call starts a context whose result goes to
`pending`. -/
theorem firstCase_start_row :
    firstCaseStartDest = some (some (Place.binding ([], 0) (binderName "pending" [1, 0, 1]))) := by
  decide +kernel

/-- Five steps from the start, the root context has started the context of
`wait_until_set`. -/
theorem firstCase_starts :
    ((firstCaseAfter 5 (Machine.start firstCaseCode)).trace.toList.any fun e => e.kind == .start [0]) = true := by
  decide +kernel

end Kernel
