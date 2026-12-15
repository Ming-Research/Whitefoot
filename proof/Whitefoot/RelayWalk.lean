import Whitefoot.RelayCase
import Whitefoot.WaitingChild
import Whitefoot.Walk

/-!
# The walk of every interleaving of the relay case

The walk (`Walk.lean`) of `relayCode` from its start under the empty
environment with every order open, testing at each machine that no strand's
next step reads the environment and that a step of the root context keeps
the started context waiting at its guard (`childKeptAt`). It carries nothing
and tests nothing where no strand has a step.
-/

namespace Kernel

/-- The test at each machine of the relay case's walk. -/
def relayNode (m : Machine SourcePt) : Bool :=
  envFree relayCode m && childKeptAt relayCode m

/-- The number of steps the relay case's walk is given. -/
def relayWalkSteps : Nat := 100

/-- The relay case's walk. -/
def relayWalkB : Bool :=
  walk relayCode ({} : Env).unordered relayNode (fun (_ : Unit) _ => ()) (fun _ _ => true)
    relayWalkSteps () (Machine.start relayCode)

end Kernel
