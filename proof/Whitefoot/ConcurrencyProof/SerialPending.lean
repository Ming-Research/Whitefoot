import Whitefoot.ConcurrencyProof.SerialLevels

/-!
# Owed steps between two adjacent levels

`SerialPending` says that a release, an end of life and the drop of a replaced
activation each match one a level down. The two executions end each handle at
the same step, so the objects' records agree and the same strand owes the
cleanup of an object whose last handle ended.
-/

namespace Kernel

/-- A step a strand owes matches the same step of the level below. -/
def SerialPending : Prop :=
  SerialStepsMatch .owed

end Kernel
