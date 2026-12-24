import Whitefoot.OverlapCase
import Whitefoot.FirstCaseState
import Whitefoot.FirstCaseSchedules
import Whitefoot.ReadyArrivals

/-!
# The states of a program with an overlap site, executed in order

`Describes` asks a symbolic run at every point a strand executes next, and
`StepStaysCovered` makes the state there cover the arrival. The symbolic code
gives an overlap site's members no run of their own (`LEAN-L8.md`). The
checks here show that an execution which takes no overlap permission still
reaches a member's entry [PAR-1, PAR-2]: the member is an activation of its
own, at the point of its call statement, and the state of that point is the
caller's. So the program's symbolic code does not describe its code under the
environment that overlaps nothing, and a premise on `Describes` has to speak
of executions that launch no site. The same source without the site has no
such arrival.
-/

namespace OverlapStatesProbe

open Kernel

def sym : SrcCode firstCaseStateSetting :=
  srcCode overlapCaseParams (stateParamsOf overlapCaseParams overlapCaseSource) overlapCaseSource

/-- Each arrival within `n` steps of the root context, under the environment
that overlaps nothing, in an activation that lacks a binding its point's
state gives a content: the statement's position, the root and what the state
gives it. The contents read are literals', which no valuation changes. -/
def uncovered {C : Type} [Code C SourcePt] (c : C) (n : Nat) : List (SPos × String × Held) :=
  let v : SValuation := { base := fun _ => none, own := fun _ => none, took := fun _ => none, place := fun _ => none }
  (List.range n).flatMap fun k =>
    ((stepsAlong c {} (List.replicate k []) (Machine.start c)).toList).flatMap fun (m : Machine SourcePt) =>
      (readyOf m).flatMap fun (_, f) =>
        match stateAt sym firstCaseDerives (SPt.of f.point) with
        | none => []
        | some st => st.roots.filterMap fun (r, ver) =>
            match contentIn (evalAll firstCaseStateSetting v st) ver, (placesAt m.store m.store f.act referentBinding r).bind m.store.get? with
            | some h, none => some (f.point.pos, r, h)
            | _, _ => none

def zero : Held := .owned (.int 64 false 0)

-- Both members' entries are reached, and at the first the caller's state
-- gives `left` the 0 its `let` wrote, which the member's activation lacks.
#guard ((uncovered overlapCaseCode 20).map (·.1)).eraseDups == [[2], [3]]
#guard (uncovered overlapCaseCode 20).contains ([2], binderName "left" [0], zero)
#guard uncovered overlapCasePlainCode 20 == []

end OverlapStatesProbe
