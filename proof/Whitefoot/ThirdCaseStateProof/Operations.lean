module

import all Init.Data.Repr
import all Init.Data.ToString.Extra
import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Basic
import all Whitefoot.ArrayRows
import all Init.Data.String.Defs
public import Whitefoot.ThirdCaseStateProof.Link

@[expose] public section

namespace Kernel.HeapCase.StateProof

set_option Elab.async false

open ObligationProblem in
/-- The counted back edge adds one with ordinary addition. Evaluate the
row's entailments using the proved equality for the same derivation. -/
theorem row_ok : rowRejections (stateParams heap) code derives = [] := by
  apply List.isEmpty_iff.mp
  simp only [rowRejections, judgeRowAct, HeapCase.derives, ObligationProblem.derives,
    derivesHeld, derivesFrom, derivesStated, derivesValues, proves, Der.provedBy_eq_fast]
  decide +kernel

end Kernel.HeapCase.StateProof
