module

public import Whitefoot.ThirdCaseStateProof.Headers
public import Whitefoot.ThirdCaseStateProof.Calls
public import Whitefoot.ThirdCaseStateProof.Bounds
public import Whitefoot.ThirdCaseStateProof.States
public import Whitefoot.ThirdCaseStateProof.Sites
public import Whitefoot.ThirdCaseStateProof.Coverage
public import Whitefoot.ThirdCaseStateProof.Complete
public import Whitefoot.ThirdCaseStateProof.Local

/-! State acceptance of the heap program. The header keeps the capacity
while the append changes the length and the next slot. The callee's four
reads use its own entry requirement. -/

@[expose] public section

namespace Kernel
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
  ⟨heap, linked_heap, bound0, bound1, bound2, bound3,
    (read_checks heap code states_ok).2⟩

theorem thirdCaseStates : ThirdCaseStates :=
  ⟨heap, linked_heap, calls_ok, states_ok⟩

end Kernel
