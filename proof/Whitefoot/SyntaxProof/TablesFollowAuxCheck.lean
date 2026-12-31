module

public import Whitefoot.SyntaxProof.TablesCert

@[expose] public section


namespace Kernel.TablesProof

set_option maxHeartbeats 4000000 in
/-- The one-symbol and row witnesses of the literal FOLLOW table. -/
theorem followAuxChecked : verifyAux nLaLit followNats followAux followSupport = true := by
  decide +kernel

end Kernel.TablesProof
