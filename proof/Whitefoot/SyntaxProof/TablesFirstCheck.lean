module

public import Whitefoot.SyntaxProof.TablesCert

/-!
# The kernel's check that the literal `FIRST_2` table is closed

A module of its own, so that its time is read from the build and a change to
the statements does not pay it again
(`research/investigations/spec-redesign/LEAN-L2.md`, "How a piece starts").
-/

@[expose] public section


namespace Kernel.TablesProof

set_option maxHeartbeats 4000000 in
/-- The literal `FIRST_2` table is closed under every lowered rule, and the
rules' symbols and the table's strings are in range. -/
theorem firstChecked : checkFirst nLaLit namesLit.length rulesNats firstNats firstAux = true := by
  decide +kernel

end Kernel.TablesProof
