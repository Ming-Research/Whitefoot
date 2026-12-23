import Whitefoot.RelayCase
import Whitefoot.WaitingChild
import Whitefoot.MachineKey
import Whitefoot.Levels

/-!
# The distinct machines of the relay case

The kernel checks the relay case's machines level by level (`Levels.lean`):
at each, no strand's next step reads the environment, and a step of the root
context keeps the started context waiting at its guard (`childKeptAt`). The
interleavings pass 104 628 machines, more than the kernel can walk; 828 of
them are distinct, in 46 levels. The question, the runs and the limits set
before them are in `research/investigations/places-and-progress/FIRST-CASE.md`.
`WaitingChildKept.lean` proves the statement from this check.

Keep the imports few: the kernel's process holds them during the check, whose
peak is close to the 4 GiB the record sets.
-/

namespace Kernel

/-- The test at each machine of the relay case. -/
def relayNode (m : Machine SourcePt) : Bool :=
  envFree relayCode m && childKeptAt relayCode m

/-- The number of levels of the relay case. -/
def relayLevelCount : Nat := 46

set_option Elab.async false

def relayStamp (tag : String) : IO Unit := do
  let status ← IO.FS.readFile "/proc/self/status"
  IO.println s!"relay levels {tag} at {← IO.monoMsNow} ms; {(status.splitOn "\n").filter (·.startsWith "VmHWM")}"

#eval relayStamp "before"

theorem relay_levels :
    levels relayCode ({} : Env).unordered relayNode
      (Machine.fixUp (atomicHeaderAt relayParams relaySource) Owned.handles) Machine.sameKeyB
      relayLevelCount (startLevel relayCode) = true := by
  decide +kernel

#eval relayStamp "after"

end Kernel
