import Whitefoot.FirstCaseProof.WalkTest

/-! One part of the first case's walk under each test of its leaf, and under a
race check that looks at later events only from an access. -/

namespace Kernel

def racesF : List Event → Bool
  | [] => false
  | a :: rest =>
    (match a.kind with
     | .access _ => rest.any (conflictE a) && (rest.zip (reachE a [] rest)).any (racesWith a)
     | _ => false) || racesF rest

def probe (leaf : List Event → Bool) : Bool :=
  walkPart firstCaseCode ({} : Env).unordered (fun _ => true) firstCasePhase (fun _ m => leaf m.trace.toList)
    (firstCaseWalkSteps - firstCaseSplit) 0 (Machine.start firstCaseCode) firstCaseFrontier firstCaseParts 0

set_option maxHeartbeats 4000000
set_option Elab.async false

theorem q_none : probe (fun _ => true) = true := by decide +kernel
theorem q_life : probe lifeEndsBeforeEnd = true := by decide +kernel
theorem q_races : probe (fun t => !racesE t) = true := by decide +kernel
theorem q_racesF : probe (fun t => !racesF t) = true := by decide +kernel
theorem q_order : probe (fun t => eventsInOrder t firstCaseOrder) = true := by decide +kernel

end Kernel
