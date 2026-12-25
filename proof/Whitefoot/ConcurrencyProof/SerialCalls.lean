import Whitefoot.ConcurrencyProof.SerialLevels

/-!
# Calls and returns between two adjacent levels

`SerialCalls` says that a call, a return and a tail transfer each match one a
level down. A member's last return is where the starter's stack goes on to the
next member: in order the return ends the member's first activation, which the
taken member leaves to the join, and by `Family.Leaves` the reduction of its
copy gives what `LevelSite.varied` left in the cell.
-/

namespace Kernel

/-- A call, a return or a tail transfer matches one step of the level below, a
member's last return included, after which the next member takes the steps. -/
def SerialCalls : Prop :=
  SerialStepsMatch .calls

end Kernel
