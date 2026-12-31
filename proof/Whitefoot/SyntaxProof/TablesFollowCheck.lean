module

public import Whitefoot.SyntaxProof.TablesCert

/-!
# The kernel's check that the literal `FOLLOW_2` table is closed

A module of its own, so that its time is read from the build and a change to
the statements does not pay it again
(`research/investigations/spec-redesign/LEAN-L2.md`, "How a piece starts").
-/

@[expose] public section


namespace Kernel.TablesProof

set_option maxHeartbeats 4000000 in
/-- The literal `FOLLOW_2` table holds `SOURCE_END` twice for each start
production and is closed under every lowered rule, given the literal
`FIRST_2` table, and its strings are in range. -/
theorem followChecked :
    checkFollow nLaLit namesLit.length rulesNats firstNats followNats startsLit firstAux followAux = true := by
  decide +kernel

end Kernel.TablesProof
