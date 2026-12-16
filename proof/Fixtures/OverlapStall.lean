import Fixtures.BoundContextSchedules
import Whitefoot.OverlapStall
import Whitefoot.WalkTests

/-!
# Controls for the first overlap case with a looping member

The returning case reaches the sum while the entry is still running.
Use it to check the starter test and to distinguish a failed test from
an incomplete traversal. A separate control exercises exhaustion, the
one read of a strand's step count.
-/

namespace OverlapStallProbe

open Kernel

-- The literal tree used by the kernel is the judgment's tree of these lines.
#guard match judgeRecord .source (linesBytes overlapStallLines) with
  | .derived t _ => Tree.same t (.node "program" (CTree.toTreeList overlapStallItems))
  | _ => false

-- Check the sizes of the two sets reported for the looping variant.
def gathers (e : Env) (size : Nat) : Bool :=
  match closureOf overlapStallCode e.unordered (fun _ => true) size with
  | .closed ms => ms.length == size
  | _ => false

#guard gathers {} 7
#guard gathers overlapTaken 52

/-- The entry is about to compute the sum after the two calls. -/
def pastJoin (m : Machine SourcePt) : Bool :=
  m.ended.isNone && !starterHeld m &&
    (m.strand? []).any fun st =>
      match st.mode, st.frames with
      | .run, f :: _ => decide (f.act = ([], 0) ∧ f.point = { fn := "main", pos := [4] })
      | _, _ => false

/-- A walk without projection reaches the sum. The closure rejects that
point, and with the same fuel it closes when the test always passes. -/
def detectsReturn (e : Env) : Bool :=
  let c := overlapCaseCode
  let env := e.unordered
  let fuel := 128
  anyWithin c env pastJoin 20 (Machine.start c) &&
    (match closureOf c env starterHeld fuel with
     | .failed m => pastJoin m
     | _ => false) &&
    closes c env (fun _ => true) fuel

#guard detectsReturn {}
#guard detectsReturn overlapTaken

-- Exhaustion can distinguish the same strand after a single step.
-- The original machine stops and the one with the counts reset steps.
#guard
  let c := overlapStallCode
  let env : Env := { exhaust := fun _ n => decide (1 ≤ n) }
  (stepBy c env (Machine.start c) []).any fun m =>
    match (stepStrand c env m []).map Machine.forget,
          (stepStrand c env m.forget []).map Machine.forget with
    | .stop .exhausted, .next .. => true
    | _, _ => false

/-- The choice that takes the site, the host terminating after no host
effect with status 7. -/
def stallHostEnds : Env :=
  { overlapTaken with inputs := { termination := some (0, .owned (exitStatusValue 7)) } }

-- The host may terminate the variant at any step, a member running among
-- them [HOST-2]: some prefix the host ended has an end and a taken member not
-- completed, so `OverlapStallRunsOn` takes a prefix the host has not
-- terminated.
#guard anyWithin overlapStallCode stallHostEnds.unordered
  (fun m => m.endedByHost && m.ended == some (.owned (exitStatusValue 7)) && !membersCompleteTest m) 20
  (Machine.start overlapStallCode)

#standard_axioms_only Kernel.stepsIgnoreTraceAndCounts Kernel.stepBy_forget
  Kernel.closes_reaches Kernel.overlapStallSites_derived Kernel.overlapStallRunsOn
  Kernel.overlapStallHostHistory Kernel.overlapStallLaterMemberRuns

end OverlapStallProbe
