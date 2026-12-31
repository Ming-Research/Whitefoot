module

public import Whitefoot.SyntaxProof.TablesCert

/-!
# The kernel's check that no two arms meet

A module of its own, so that its time is read from the build and a change to
the statements does not pay it again
(`research/investigations/spec-redesign/LEAN-L2.md`, "How a piece starts").
-/

@[expose] public section


namespace Kernel.TablesProof

set_option maxHeartbeats 4000000 in
/-- The overlap pairs cover the literal overlap masks, and no two arms of one
nonterminal have `SELECT_2` rows, computed from the literal tables, that one
pair of tokens can match. -/
theorem armsChecked :
    checkArms nLaLit rulesNats firstNats followNats overlapLit extraNats firstAux followAux = true := by
  decide +kernel

end Kernel.TablesProof
