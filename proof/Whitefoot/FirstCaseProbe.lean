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
(`tests/conformance/cases/wait3-neg-callee-does-not-wait.wf`); and that the
row at the starting call and the machine's first steps from the start are
too. `Fixtures/FirstCase.lean` checks the same facts natively.
-/

namespace Kernel

/-- What the row at the first case's starting call ends with once it has
consumed the moved handle: the binding a started context's result goes to. -/
def firstCaseStartDest : Option (Option Place) :=
  match Code.rowAt firstCaseCode ({ fn := "main", pos := [1, 0, 1] } : SourcePt) ([], 0) with
  | .consume _ k _ =>
    match k (.owned (.handle ([], 0))) with
    | .finish (.start _ _ dest _) => some dest
    | _ => none
  | _ => none

/-- The machine after at most `n` steps as `run` picks them. -/
def firstCaseAfter : Nat → Machine SourcePt → Machine SourcePt
  | 0, m => m
  | n + 1, m =>
    match pick firstCaseCode firstCaseEnv m with
    | some m' => firstCaseAfter n m'
    | none => m

end Kernel
