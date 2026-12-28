import Whitefoot.DescribeProof.Expressions.GuardPositions
import Fixtures.GuardEntry
import Whitefoot.DescribeProof.Expressions.Handles

/-!
# Source and waiting-frame inputs to the expression walks (#2225)
-/

namespace WaitingReads

open Kernel Kernel.DescribeProof

example : ∀ (R : Reader) src, R.Reads src → GuardPositions (R.source src) :=
  guardPositions_of_reads

example : EveryDescribed HandlesRead :=
  handlesRead_of_waiting

end WaitingReads
