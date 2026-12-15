import Whitefoot.FirstCaseDivisionWalk

/-!
# Probes of the division variants of the first case

`Whitefoot/FirstCaseDivision.lean` builds two variants of the first
concurrent case whose started context's block sets the shared state to
`2_u64 / value^`, one keeping the atomic statement's guard and one without
it; `Whitefoot/FirstCaseDivisionStuck.lean` proves what one schedule does on
each, and `Whitefoot/FirstCaseDivisionWalk.lean` that no execution of the
guarded one is stuck. These guards check, natively, what those files take as
built: each variant's literal bytes are its lines', its literal tree is the
one the model's judgment derives from those bytes, and its lines differ from
the first case's only at the lines the variant replaces; chapter 12's views
pass both variants, as they pass the first case; and the interpreter's
execution of the guarded variant ends with status 0, its state having been
set to 1 by the root context and then to 2 / 1 by the started context. They
also check that the kind of walk the guarded variant's safety rests on sees
the unguarded variant's stuck division: run on that variant, it is false
with its stuck test and true with that test left out.
-/

namespace FirstCaseDivisionProbe

open Kernel

/-- The indices at which two lists of lines differ, for lists of one
length. -/
def differingLines (a b : List String) : List Nat :=
  ((a.zip b).zipIdx.filter fun ((x, y), _) => x != y).map (·.2)

/-- The index of a line of the first case. -/
def lineOf (l : String) : Option Nat := firstCaseLines.findIdx? (· == l)

-- The literal bytes are the lines', and the literal trees are the trees the
-- model's judgment derives from them.
#guard guardedDivisionBytes == linesBytes guardedDivisionLines
#guard unguardedDivisionBytes == linesBytes unguardedDivisionLines
#guard match judgeRecord .source guardedDivisionBytes with
  | .derived t _ => Tree.same t guardedDivisionTree
  | _ => false
#guard match judgeRecord .source unguardedDivisionBytes with
  | .derived t _ => Tree.same t unguardedDivisionTree
  | _ => false

-- The guarded variant differs from the first case only at the block's
-- assignment, which divides; the unguarded variant also at the atomic
-- statement's first line, which has no guard.
#guard guardedDivisionLines.length == firstCaseLines.length
#guard unguardedDivisionLines.length == firstCaseLines.length
#guard match lineOf firstCaseSetLine with
  | some i =>
    differingLines firstCaseLines guardedDivisionLines == [i] &&
      guardedDivisionLines[i]? == some divisionSetLine
  | none => false
#guard match lineOf firstCaseGuardLine, lineOf firstCaseSetLine with
  | some g, some i =>
    differingLines firstCaseLines unguardedDivisionLines == [g, i] &&
      unguardedDivisionLines[g]? == some unguardedAtomicLine &&
      unguardedDivisionLines[i]? == some divisionSetLine
  | _, _ => false

-- Chapter 12's views pass both variants, as they pass the first case.
#guard sourceRejections firstCaseParams (readSource guardedDivisionTree) firstCaseTyping == []
#guard sourceRejections firstCaseParams (readSource unguardedDivisionTree) firstCaseTyping == []

-- The guarded variant's execution ends with status 0.
#guard match Kernel.run guardedDivisionCode firstCaseEnv 2000 with
  | .ended h _ => h == .owned (exitStatusValue 0)
  | _ => false

-- The walk of every interleaving of the unguarded variant is false with
-- the stuck test, and true without it: the stuck test alone refuses it,
-- not the bound and not the test where no strand has a step, which here
-- every machine passes.
#guard walk unguardedDivisionCode ({} : Env).unordered (envFree unguardedDivisionCode)
  (fun _ _ => ()) (fun _ _ => true) 40 () (Machine.start unguardedDivisionCode)
#guard !walk unguardedDivisionCode ({} : Env).unordered
  (fun m => envFree unguardedDivisionCode m && noneStuck unguardedDivisionCode ({} : Env).unordered m)
  (fun _ _ => ()) (fun _ _ => true) 40 () (Machine.start unguardedDivisionCode)

end FirstCaseDivisionProbe
