module

import all Init.Data.Repr
import all Init.Data.ToString.Extra
import all Init.Data.String.Defs
public import Whitefoot.RelayCase
public import Whitefoot.WaitingChild
public import Whitefoot.MachineKey
public import Whitefoot.Levels

/-!
# The distinct machines of the relay case

The kernel checks the relay case's machines level by level (`Levels.lean`):
at each, no strand's next step reads the environment, and a step of the root
context keeps the started context waiting at its guard (`childKeptAt`). The
interleavings pass more machines than the kernel can walk; the return of `run` now
has a level for the join after saving its result. The question and the runs are in
`research/investigations/places-and-progress/FIRST-CASE.md`.
`WaitingChildKept.lean` proves the statement from this check.

Keep the imports few: the kernel's process holds them during the check.
-/

@[expose] public section


namespace Kernel

/-- The test at each machine of the relay case. -/
def relayNode (m : Machine SourcePt) : Bool :=
  envFree relayCode m && childKeptAt relayCode m

/-- The number of levels of the relay case. -/
def relayLevelCount : Nat := 57

theorem relay_levels :
    levels relayCode ({} : Env).unordered relayNode
      (Machine.fixUp (atomicHeaderAt relayParams relaySource) firstCaseWalk) Machine.sameKeyB
      relayLevelCount (startLevel relayCode) = true := by
  decide +kernel

end Kernel
