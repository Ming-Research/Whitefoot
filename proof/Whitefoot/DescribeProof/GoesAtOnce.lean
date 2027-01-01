module

public import Whitefoot.Step

/-!
# The controls that go on at once

The controls after which a strand goes on in its activation with only cleanup left.
-/

@[expose] public section

namespace Kernel

namespace DescribeProof.Arrivals

section Machines

variable {P : Type}

/-- A row whose strand goes on in the activation with only cleanup left. -/
def GoesAtOnce : Control P → Prop
  | .goto _ | .scopeExit .. | .start .. | .create .. | .share .. | .input .. | .atomicEnd _ => True
  | .host _ _ waits _ _ _ => waits = false
  | _ => False

end Machines

end DescribeProof.Arrivals

end Kernel
