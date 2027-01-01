module

public import Whitefoot.DescribeProof.ClauseReads.Invariants
public import Whitefoot.ThirdCaseChecks

@[expose] public section

namespace Kernel.HeapCase.StateProof

theorem listed {α : Type} {xs : List α} {f : α → Option Bool}
    (checks : xs.filterMap f = [true]) {x : α} (mem : x ∈ xs) :
    (f x).getD true = true := by
  cases h : f x with
  | none => rfl
  | some b =>
    have hb : b ∈ xs.filterMap f := List.mem_filterMap.mpr ⟨x, mem, h⟩
    rw [checks] at hb
    exact List.mem_singleton.mp hb

/-- Every header lookup is a table entry. The default transfer is a step,
so the finite check covers even a point not known in advance. -/
theorem headers_of_checks (c : SrcCode setting) (hs : headerChecks c 1 = [true]) :
    HeadersAccepted setting c derives := by
  intro q e acts h st into state
  have mem := DescribeProof.into_mem into (by intro _ _ eq; cases eq)
  unfold headerChecks at hs
  have good := listed hs mem
  simp only [Option.getD_some, state, Option.any_some, Bool.and_eq_true,
    Option.isNone_iff_eq_none] at good
  exact good.2

theorem read_checks (l : Linked) (c : SrcCode setting)
    (ok : stateRejections (stateParams l) l.src c derives = []) :
    invariantRejections c derives = [] ∧ subscriptRejections c derives = [] := by
  simp only [stateRejections, List.append_eq_nil_iff] at ok
  exact ⟨ok.1.1.1.2, ok.1.1.1.1.1.1.1.2⟩

end Kernel.HeapCase.StateProof
