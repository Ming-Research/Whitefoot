import Whitefoot.OpProof.Hull
import Whitefoot.OpProof.FactsExact
import Whitefoot.OpProof.FactsOther

/-!
# Soundness of the operation table's Result facts

The corner hull theorem supplies the premise of both integer groups.
The three groups together cover every scalar row.
-/

namespace Kernel

theorem resultFactsSoundExact : ResultFactsSoundExact :=
  FactsExact.resultFactsSoundExact_of_cornerHullExact cornerHullExact

theorem resultFactsSoundIntOther : ResultFactsSoundIntOther :=
  resultFactsSoundIntOther_of_cornerHullExact cornerHullExact

theorem resultFactsSound : ResultFactsSound :=
  resultFactsSound_of_groups resultFactsSoundExact resultFactsSoundIntOther resultFactsSoundRest

end Kernel
