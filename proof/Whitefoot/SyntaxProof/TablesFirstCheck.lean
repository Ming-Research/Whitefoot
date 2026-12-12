import Lean
import Whitefoot.SyntaxProof.TablesCert

/-!
# The kernel's check that the literal `FIRST_2` table is closed

A module of its own, so that its time is read from the build and a change to
the statements does not pay it again
(`research/investigations/spec-redesign/LEAN-L2.md`, "How a piece starts").
-/

namespace Kernel.TablesProof

set_option maxHeartbeats 4000000 in
/-- The literal `FIRST_2` table is closed under every lowered rule, and the
rules' symbols and the table's strings are in range. -/
theorem firstChecked : checkFirst nLaLit namesLit.length rulesNats firstNats firstAux = true := by
  decide +kernel

end Kernel.TablesProof

set_option Elab.async false

open Lean Elab Command

elab "#ms " tag:ident " in " cmd:command : command => do
  let start ← IO.monoMsNow
  elabCommand cmd
  let stop ← IO.monoMsNow
  logInfo m!"{tag.getId} took {stop - start} ms"

namespace Kernel.TablesProof

set_option maxHeartbeats 4000000

#ms auxFirst in
theorem timedFirstAux : verifyAux nLaLit firstNats firstAux firstSupport = true := by decide +kernel

#ms first in
theorem timedFirst : checkFirst nLaLit namesLit.length rulesNats firstNats firstAux = true := by decide +kernel

#ms auxFollow in
theorem timedFollowAux : verifyAux nLaLit followNats followAux followSupport = true := by decide +kernel

#ms follow in
theorem timedFollow :
    checkFollow nLaLit namesLit.length rulesNats firstNats followNats startsLit firstAux followAux = true := by
  decide +kernel

#ms arms in
theorem timedArms :
    checkArms nLaLit rulesNats firstNats followNats overlapLit extraNats firstAux followAux = true := by
  decide +kernel

end Kernel.TablesProof
