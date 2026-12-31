import Fixtures.MemberProbe
import Whitefoot.CallProof.HandBackNone

/-! Sites written by hand whose members bind a reference that outlives them,
beside sites whose members bind none. The check of the names handed back
refuses the first, as the judgment that permits a site does. -/

namespace HandBackNone

open Kernel MemberProbe

def permitted (p : Program) : Bool :=
  p.code.sites.all fun s => sitePermitted p.code.base.params p.code.base.source s

-- One statement of the run declares the reference, by deliveries inside it.
#guard !delivered.code.handsNothing && !permitted delivered
-- One statement assigns a reference declared before the run, in one branch.
#guard !(branched 1 2 (refTo "y" [1])).code.handsNothing && !permitted (branched 1 2 (refTo "y" [1]))
-- Members of a site inside a member assign references of the outer scope.
#guard !exchanged.code.handsNothing
-- The members only read through a reference declared before the run.
#guard (moved 3).code.sites.length == 1 && (moved 3).code.handsNothing
-- The derived sites of the same sources hand nothing back.
#guard ({ delivered with sites := none } : Program).code.handsNothing
#guard ({ exchanged with sites := none } : Program).code.handsNothing

end HandBackNone
