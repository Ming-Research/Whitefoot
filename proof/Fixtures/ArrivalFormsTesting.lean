import Fixtures.ArrivalMoments
import Fixtures.LoopFormsTesting

/-!
# Arrivals on the ways out of nested loops and blocks (#2028)

`ArrivalMoments` compares each arrival of eleven runs with its step's moment:
the references valid [REF-2], the store at the roots the state has, and where
the bindings are. The runs of `LoopFormsTesting` leave several loops and blocks
on one edge, by `continue` and `break` of an outer loop, after a call and from
an arm with binders. Every arrival there agrees with its moment too, so the
definitions `InvariantRootsLive` speaks of admit these executions.
-/

namespace ArrivalFormsTesting

open DeclaredPlaces (params)
open ArrivalMoments LoopFormsTesting

-- What takes `Unit` here is computed only by the checks below. Every file that
-- imports this one would compute a plain value again as it loads.
def runs (_ : Unit) : List (String × List (Except String Step)) := programs.map fun p => (p.what, stepsOf params p.text)

/-- The arrivals of the runs for which a comparison fails, and the steps that
cannot be checked. -/
def bad (comparison : Seen → Bool) : List String :=
  (runs ()).flatMap fun (what, steps) => (failing comparison steps).map (s!"{what}: " ++ ·)

#eval ClauseReadTesting.report "references" (bad (·.moment))
#eval ClauseReadTesting.report "stores" (bad (·.held))
#eval ClauseReadTesting.report "bindings' places" (bad (·.placed))
#guard (runs ()).all fun (_, steps) => (okSteps steps).all (·.made)

/-- The steps of a run that pass a point the machine does not stand at. -/
def passing (p : Program) (tag : String) : List String :=
  (okSteps (stepsOf params p.text)).filterMap fun s => if s.seen.any (·.tag == tag) then some s.text else none

-- The ways these programs are for are taken, each once.
#guard (passing continued "header").contains "main [2, 0, 2, 0, 1, 0, 1] 0 to [2, 0, 0] 0"
#guard passing broken "edge 0 invariant 0" == ["main [1, 0, 1, 0, 1, 0, 1] 0 to [2] 0"]
#guard passing matched "edge 0 invariant 0" == ["main [2, 0, 1, 1, 1] 0 to [3] 0"]
#guard passing called "edge 0 invariant 0" ==
  ["main [1, 0, 1, 0, 0] 1 to [1] 3", s!"main [1, 0, 1] {Kernel.leavePhase 1} to [1] 3"]

end ArrivalFormsTesting
