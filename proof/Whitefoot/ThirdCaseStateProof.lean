module

import all Init.Data.Repr
import all Init.Data.ToString.Extra
import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Basic
import all Whitefoot.ArrayRows
import all Init.Data.String.Defs
public import Whitefoot.ThirdCaseStateProof.Sites
public import Whitefoot.ThirdCaseStateProof.Coverage
public import Whitefoot.ThirdCaseStateProof.Complete
public import Whitefoot.ThirdCaseStateProof.Local

/-! State acceptance of the heap program. The header keeps the capacity
while the append changes the length and the next slot. The callee's four
reads use its own entry requirement. -/

@[expose] public section

namespace Kernel
namespace HeapCase.StateProof

set_option Elab.async false

private theorem headers : headerChecks code 1 = [true] := by decide +kernel

private theorem room : requirements code "place_back#1" = [true] := by decide +kernel

private theorem length_result : requirements code "total" = [true] := by decide +kernel

private theorem bounds : bound code 0 ∧ bound code 1 ∧ bound code 2 ∧ bound code 3 := by
  decide +kernel

private theorem calls_ok : callRejections code derives = [] :=
  List.isEmpty_iff.mp (by decide +kernel)

private theorem states_ok :
    stateRejections (stateParams heap) heap.src code derives = [] :=
  List.isEmpty_iff.mp (by decide +kernel)

end HeapCase.StateProof
open HeapCase HeapCase.StateProof

theorem thirdCaseComplete : ThirdCaseComplete := by
  refine ⟨heap, linked_heap, settled, ?_, ?_⟩
  · have h := congrArg List.length sites
    rw [List.length_map] at h
    exact h
  · intro n hn
    refine ⟨List.all_eq_true.mp declarations n hn, ?_⟩
    rw [← sites] at hn
    exact List.mem_map.mp hn

theorem thirdCaseHeaders : ThirdCaseHeaders :=
  ⟨heap, linked_heap, headers, headers_of_checks code headers⟩

theorem thirdCaseLocal : ThirdCaseLocal :=
  ⟨heap, linked_heap, local_result, (read_checks heap code states_ok).1⟩

theorem thirdCaseRoom : ThirdCaseRoom :=
  ⟨heap, linked_heap, room⟩

theorem thirdCaseLength : ThirdCaseLength :=
  ⟨heap, linked_heap, length_result⟩

theorem thirdCaseBounds : ThirdCaseBounds :=
  ⟨heap, linked_heap, bounds.1, bounds.2.1, bounds.2.2.1, bounds.2.2.2,
    (read_checks heap code states_ok).2⟩

theorem thirdCaseStates : ThirdCaseStates :=
  ⟨heap, linked_heap, calls_ok, states_ok⟩

end Kernel
