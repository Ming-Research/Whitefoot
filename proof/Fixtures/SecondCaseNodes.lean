import Fixtures.SecondCaseQuiet

/-!
# The walk of the second program's machines

`nodesWalked` checks `nodeB`, the evidence that reads no history, at each
machine of the one execution under `inputs`. `SecondCaseJoint.lean` checks the
evidence that reads the history on the same machines and joins the two. Each
check is the largest thing in its module, so that one Lean process does not
hold the terms of both.
-/

namespace SecondCaseRuns.LoweredWalk
open Kernel OwnFixture

theorem nodesWalked :
    walk secondCaseLowered inputs nodeB (fun _ _ => ()) (fun _ _ => true) 128 () start = true := by
  decide +kernel

end SecondCaseRuns.LoweredWalk
