import Whitefoot.FirstCase
import Whitefoot.WalkSafe
import Whitefoot.RaceByEvents

/-!
# The walk of every interleaving of the first concurrent case

The kernel follows every interleaving of `firstCaseCode` from its start under
the empty environment with every order open (`walk`, `Walk.lean`), by
`decide +kernel`. At each machine it tests that no strand's next step reads
the environment and no strand is stuck (`checked`, `WalkSafe.lean`); at each
machine where no strand has a step, that the execution ended with status 0,
that its trace ends each handle of the shared object before the object's end
of life and that before the end (`lifeEndsBeforeEnd`), and that its trace
has no race by the check by events (`racesE`, `RaceByEvents.lean`).
`FirstCaseSafety.lean` carries it to every environment with `walk_safe` and
turns it into the first case's statements.

The walk alone is in this file, since it is the costliest step of the
proofs; what it costs is in
`research/investigations/places-and-progress/FIRST-CASE.md`.
-/

namespace Kernel

/-- The test where no strand has a step: the execution ended with status 0,
each object's end of life comes after the ends of its handles and before the
end, and the trace has no race. -/
def endsSafely {P : Type} (_ : Unit) (m : Machine P) : Bool :=
  m.ended == some (.owned (exitStatusValue 0)) && lifeEndsBeforeEnd m.trace.toList &&
    !racesE m.trace.toList

/-- Every interleaving of the first case, under the empty environment with
every order open, passes `checked` at each machine and `endsSafely` where no
strand has a step, and none takes 40 steps. -/
theorem firstCase_walk :
    walk firstCaseCode ({} : Env).unordered (checked firstCaseCode) (fun _ _ => ()) endsSafely 40 ()
      (Machine.start firstCaseCode) = true := by
  decide +kernel

end Kernel
