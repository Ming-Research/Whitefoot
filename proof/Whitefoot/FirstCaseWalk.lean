import Whitefoot.FirstCase
import Whitefoot.Walk
import Whitefoot.RaceByEvents

/-!
# The walk of every interleaving of the first concurrent case

The kernel follows every interleaving of `firstCaseCode` from its start under
the empty environment with every order open (`walk`, `Walk.lean`), by
`decide +kernel`. At each machine it tests that no strand's next step reads
the environment and no strand is stuck (`checked`); at each machine where no
strand has a step, that the execution ended with status 0, that its trace
ends each handle of the shared object before the object's end of life and
that before the end (`lifeEndsBeforeEnd`), and that its trace has no race by
the check by events (`racesE`, `RaceByEvents.lean`). The checks of each
machine hold `envFree`, so the walk is true under every environment with
every order open (`firstCase_walk_every`). `FirstCaseSafety.lean` turns it
into the first case's statements.

The walk alone is in this file, which costs the kernel about a minute: the
measurement of the walk with these checks split apart is in
`research/investigations/places-and-progress/FIRST-CASE.md`.
-/

namespace Kernel

/-- The test where no strand has a step: the execution ended with status 0,
each object's end of life comes after the ends of its handles and before the
end, and the trace has no race. -/
def endsSafely {P : Type} (_ : Unit) (m : Machine P) : Bool :=
  m.ended == some (.owned (exitStatusValue 0)) && lifeEndsBeforeEnd m.trace.toList &&
    !racesE m.trace.toList

#guard walk firstCaseCode ({} : Env).unordered (checked firstCaseCode) (fun _ _ => ()) endsSafely 40 ()
  (Machine.start firstCaseCode)

/-- Every interleaving of the first case, under the empty environment with
every order open, passes `checked` at each machine and `endsSafely` where no
strand has a step, and none takes 40 steps. -/
theorem firstCase_walk :
    walk firstCaseCode ({} : Env).unordered (checked firstCaseCode) (fun _ _ => ()) endsSafely 40 ()
      (Machine.start firstCaseCode) = true := by
  decide +kernel

/-- The walk is true under every environment with every order open. -/
theorem firstCase_walk_every (env : Env) :
    walk firstCaseCode env.unordered (checked firstCaseCode) (fun _ _ => ()) endsSafely 40 ()
      (Machine.start firstCaseCode) = true := by
  rw [walk_unordered_envFree (env₂ := ({} : Env)) checked_envFree]
  exact firstCase_walk

end Kernel
