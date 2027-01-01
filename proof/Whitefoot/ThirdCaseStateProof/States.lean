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

private theorem row_ok : rowRejections (stateParams heap) code derives = [] :=
  List.isEmpty_iff.mp (by decide +kernel)

theorem subscript_ok : subscriptRejections code derives = [] :=
  List.isEmpty_iff.mp (by decide +kernel)

private theorem payload_ok : payloadRejections code derives = [] :=
  List.isEmpty_iff.mp (by decide +kernel)

private theorem range_ok : rangeRejections code derives = [] :=
  List.isEmpty_iff.mp (by decide +kernel)

private theorem exit_ok : exitRejections (stateParams heap) heap.src code derives = [] :=
  List.isEmpty_iff.mp (by decide +kernel)

theorem invariant_ok : invariantRejections code derives = [] :=
  List.isEmpty_iff.mp (by decide +kernel)

private theorem typeInvariant_ok : typeInvariantRejections code derives = [] :=
  List.isEmpty_iff.mp (by decide +kernel)

private theorem entry_ok : entryRejections code derives = [] :=
  List.isEmpty_iff.mp (by decide +kernel)

private theorem formation_ok : formationRejections heap.src code derives = [] :=
  List.isEmpty_iff.mp (by decide +kernel)

theorem states_ok :
    stateRejections (stateParams heap) heap.src code derives = [] := by
  simp only [stateRejections, List.append_eq_nil_iff]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨row_ok, subscript_ok⟩, payload_ok⟩, range_ok⟩, exit_ok⟩,
    invariant_ok⟩, typeInvariant_ok⟩, entry_ok⟩, formation_ok⟩

end Kernel.HeapCase.StateProof
