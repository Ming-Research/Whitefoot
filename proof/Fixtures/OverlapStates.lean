import Whitefoot.OverlapCase
import Whitefoot.FirstCaseState
import Whitefoot.FirstCaseSchedules
import Whitefoot.ReadyArrivals
import Whitefoot.RootPlaces

/-!
# The states of a program with an overlap site, executed in order

A site's members run as activations of their own even where the site's
permission is not taken, one after another [PAR-1]. Each is a statement of the
activation that reached the site, and the state of its point is that
activation's. The checks here run the first overlap case in order to its end
and read each arrival as `ArrivalsCoveredIn` does: every root the state at the
arrival's point gives a content is there, at the members' entries and at their
return points as at every other point.
-/

namespace OverlapStatesProbe

open Kernel

def sym : SrcCode firstCaseStateSetting :=
  srcCode overlapCaseParams (stateParamsOf overlapCaseParams overlapCaseSource) overlapCaseSource

/-- The machines of a run of the root context under the environment that
overlaps nothing, newest first, for at most `n` steps after `ms`. -/
def machines {C : Type} [Code C SourcePt] (c : C) : Nat → List (Machine SourcePt) → List (Machine SourcePt)
  | 0, ms => ms
  | n + 1, ms =>
    match ms.head?.bind fun m => stepBy c {} m [] with
    | some m => machines c n (m :: ms)
    | none => ms

/-- The arrivals of that run, as `ArrivalsCoveredIn` reads them. -/
def arrivals {C : Type} [Code C SourcePt] (c : C) : List (SourcePt × ArrivalAt firstCaseStateSetting) :=
  readyArrivals firstCaseStateSetting (fun _ => ()) sym.joinOf sym.preds sym.opens referentBinding
    (fromStart (machines c 60 [Machine.start c]))

/-- Each arrival at a point with no state, and each root whose content the
state at an arrival's point gives and the arrival's store lacks: the point's
position and phase and the root's name. The contents read are literals', which
no valuation changes. -/
def uncovered {C : Type} [Code C SourcePt] (c : C) : List (SPos × Nat × String) :=
  let v : SValuation := { base := fun _ => none, own := fun _ => none, took := fun _ => none, place := fun _ => none }
  (arrivals c).flatMap fun (pt, a) =>
    match stateAt sym firstCaseDerives (SPt.of pt) with
    | none => [(pt.pos, pt.phase, "no state")]
    | some st => st.roots.filterMap fun (r, ver) =>
        match contentIn (evalAll firstCaseStateSetting v st) ver, (a.place r).bind a.store.get? with
        | some _, none => some (pt.pos, pt.phase, r)
        | _, _ => none

/-- The arrivals at members' entries and return points. -/
def atMembers {C : Type} [Code C SourcePt] (c : C) : List (SPos × Nat) :=
  (arrivals c).filterMap fun (pt, _) =>
    if pt.caller.isSome || pt.phase == memberReturnPhase then some (pt.pos, pt.phase) else none

-- The run is whole, and arrives at both members' entries and return points.
#guard ((machines overlapCaseCode 60 [Machine.start overlapCaseCode]).head?.bind (·.ended)).isSome
#guard atMembers overlapCaseCode == [([2], 0), ([2], 10), ([3], 0), ([3], 10)]
#guard uncovered overlapCaseCode == []
#guard atMembers overlapCasePlainCode == []
#guard uncovered overlapCasePlainCode == []

end OverlapStatesProbe
