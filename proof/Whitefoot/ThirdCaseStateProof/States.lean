module

public import Whitefoot.ThirdCaseStateProof.Operations
public import Whitefoot.ThirdCaseStateProof.Places
public import Whitefoot.ThirdCaseStateProof.Contracts
public import Whitefoot.ThirdCaseStateProof.Formation

@[expose] public section

namespace Kernel.HeapCase.StateProof

theorem states_ok :
    stateRejections (stateParams heap) heap.src code derives = [] := by
  simp only [stateRejections, List.append_eq_nil_iff]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨row_ok, subscript_ok⟩, payload_ok⟩, range_ok⟩, exit_ok⟩,
    invariant_ok⟩, typeInvariant_ok⟩, entry_ok⟩, formation_ok⟩

end Kernel.HeapCase.StateProof
