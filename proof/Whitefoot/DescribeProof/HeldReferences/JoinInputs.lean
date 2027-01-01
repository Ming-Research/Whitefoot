module

public import Whitefoot.StateProof.JoinParts

/-! # Root versions on the chosen input of a join [STATE-3] -/

@[expose] public section

namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Growing StateProof.Extend StateProof.JoinStages StateProof.JoinCovered

variable {σ : StateSetting}

/-- A join either uses the root's old version directly or puts its
name at the input taken in the new version's list. -/
theorem join_input {j : String} {fork : State σ} {inputs : List (State σ)} {i k : Nat} {S first J : State σ}
    {v : SValuation} (take : Take j fork inputs i k S first J v) {rv : String × String} (mem : rv ∈ J.roots) :
    ∃ y, S.rootVer rv.1 = some y ∧ J.tyOf rv.2 = J.tyOf y ∧
      (rv.2 = y ∨ (rv.2 = joinedVer j rv.1 ∧ ∃ (ins : List String) (ty : σ.Ty), ins[i]? = some y ∧
        (⟨rv.2, .ver (.joined j ins), ty⟩ : SNode σ) ∈ J.nodes)) := by
  rw [take.grows.roots] at mem
  rcases joinVersions_roots j inputs _ _ take.baseHas rv mem with ⟨q, hq, rfl⟩ | ⟨hm, no⟩
  · obtain ⟨y, from_⟩ := take.rootJoined q hq
    obtain ⟨ty, typed⟩ := tyOf_of_has (take.baseHas q hq)
    have node := joinVersions_nodes j inputs _ _ take.baseHas (fun q' _ => take.baseNew q'.1)
      take.rootsOnce q hq ty typed
    refine ⟨y, from_.root, from_.type, .inr ⟨rfl, _, ty, ?_, take.grows.nodes.subset node⟩⟩
    rw [List.getElem?_map, take.input]
    simp [from_.root]
  · refine ⟨rv.2, ?_, rfl, .inl rfl⟩
    cases all : (liveInputs σ inputs).all fun (_, s) => s.rootVer rv.1 == some rv.2 with
    | true => exact beq_iff_eq.1 (List.all_eq_true.1 all (i, S) take.taken)
    | false =>
      have joined : rv ∈ joinedRoots (liveInputs σ inputs) first :=
        List.mem_filter.2 ⟨hm, by show (!_) = true; rw [all]; rfl⟩
      exact absurd rfl (no rv joined)

/-- When the roots of the input are common to the live inputs, each
gets a version in the join. A root need not keep its old version. -/
theorem join_retains {j : String} {fork : State σ} {inputs : List (State σ)} {i k : Nat} {S first J : State σ}
    {v : SValuation} (take : Take j fork inputs i k S first J v)
    (common : ∀ r ver, (r, ver) ∈ S.roots → ∀ q ∈ liveInputs σ inputs, (q.2.rootVer r).isSome = true)
    (r ver : String) (mem : (r, ver) ∈ S.roots) : ∃ x, J.rootVer r = some x := by
  obtain ⟨x, found⟩ := Option.isSome_iff_exists.1 (common r ver mem (k, first) take.live)
  have base : (r, x) ∈ commonRoots (liveInputs σ inputs) first :=
    List.mem_filter.2 ⟨mem_of_lookup _ found, List.all_eq_true.2 (common r ver mem)⟩
  have has : (baseOf j fork inputs first).rootVer r ≠ none := lookup_ne_none (x := r) (b := x) _ base
  have kept := joinVersions_keeps j inputs r (joinedRoots (liveInputs σ inputs) first) _ has
  unfold State.rootVer
  rw [take.grows.roots]
  change ∃ x, (versionsOf j fork inputs first).rootVer r = some x
  cases result : (versionsOf j fork inputs first).rootVer r with
  | none => exact absurd result kept
  | some y => exact ⟨y, rfl⟩

end Kernel.DescribeProof.HeldReferences
