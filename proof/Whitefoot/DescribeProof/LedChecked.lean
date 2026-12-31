module

public import Whitefoot.DescribeProof.LedPositions

/-!
# The operands of a checked step (part L8, #2191)

The checking state and the reading state can have different bindings.
Compare only the nodes of the offsets up to this step and the reads of
entry versions in the comparison, leaving all later offsets unrestricted.
-/

@[expose] public section


namespace Kernel.LedAlike

open StateProof StateProof.Growing StateProof.Iterations

variable {σ : StateSetting}

theorem index_mem {path : SPath} {i : String} (mem : SStep.index i ∈ path) :
    i ∈ path.subscripts :=
  List.mem_filterMap.2 ⟨.index i, mem, rfl⟩

theorem earlier_operand {check st : State σ} {u v : SValuation} {i : String}
    (past : Earlier check u st v) (read : check.readsVal i = true)
    (same : st.canon i = check.canon i) (well : check.WellFormed = true) (after : st.WellFormed = true)
    (typed : ValueTyped check u i) :
    check.node? (check.canon i) = st.node? (st.canon i) ∧
    ∀ z, offsetAt st v i = some z → ∃ b g, OperandHolds σ check u i (.owned (.int b g z)) := by
  have has := has_of_isVal (show check.isVal (check.canon i) = true from read)
  constructor
  · obtain ⟨n, mem, name⟩ := node_of_has has
    rw [same, ← name, node?_of_mem (wf_parts well).1 mem, node?_of_mem (wf_parts after).1 (past.sub n mem)]
  · intro z offset
    unfold offsetAt contentIndex at offset
    split at offset
    · next b g _ value =>
      cases offset
      have content := contentValue_some value
      rw [same, ← past.value has] at content
      obtain ⟨ty, type⟩ := tyOf_of_has has
      exact ⟨b, g, content, ty, type, typed _ _ content type⟩
    · cases offset

/-- Assemble the data used by the walk from one earlier check. The
initial run offset, if any, participates in the position comparison too. -/
theorem checked (laws : StateLaws σ) {derives : State σ → Obligation → Bool}
    (sound : DerivesSound σ derives) {check st : State σ} {u v : SValuation} {a b : ArrivalAt σ}
    {root : String} {d : FormalReads} {ty : σ.Ty} {path : SPath} {step : SStep}
    (well : check.WellFormed = true) (after : st.WellFormed = true)
    (past : Earlier check u st v) (covered : CoversUnder σ check b u) (folds : StoresFold b)
    (formal : check.formal? root = some d)
    (version : ∃ ver, check.rootVer root = some ver ∧ check.tyOf ver = some ty)
    (listed : check.partListed derives root path step = true)
    (bound : ∀ i, step = .index i → Bounded derives check root path i)
    (indexed : Indexed st v (path ++ [step]))
    (operands : ∀ i ∈ (path ++ [step]).subscripts, check.readsVal i = true ∧
      st.canon i = check.canon i ∧ ValueTyped check u i)
    (entries : ∀ n ∈ check.nodes, ∀ x ∈ d.params, n.kind = .val (.read (entryVerName x) []) →
      (σ.range n.ty).isSome = true →
      ∃ h, contentIn (evalAll σ u check) n.name = some h ∧ typedHeld σ h n.ty = true) :
    CheckedAt derives st v a root d ty path step check u b := by
  have front : ∀ i ∈ path.subscripts, i ∈ (path ++ [step]).subscripts := by
    intro i h
    unfold SPath.subscripts
    rw [List.filterMap_append]
    exact List.mem_append_left _ h
  have each := fun i h => earlier_operand past (operands i h).1 (operands i h).2.1
    well after (operands i h).2.2
  refine ⟨well, covered, folds, formal, version, fun i h => (each i (front i h)).1,
    List.all_eq_true.2 (fun i h => (operands i (front i h)).1), ?_, listed, bound, ?_, ?_⟩
  · rintro i rfl
    exact (each i (index_mem (List.mem_append_right _ List.mem_cons_self))).2
  · intro choice
    have actual : ∀ i ∈ (path ++ [step]).subscripts, ∃ bits sign z, offsetAt st v i = some z ∧
        OperandHolds σ check u i (.owned (.int bits sign z)) := by
      intro i h
      obtain ⟨z, off⟩ := indexed i h
      obtain ⟨bits, sign, held⟩ := (each i h).2 z off
      exact ⟨bits, sign, z, off, held⟩
    obtain ⟨n, inside, matched⟩ := covered_path laws sound well covered folds
      (entry_reads a.entry d well past entries) actual choice
    refine ⟨_, n, inside, matched, ?_⟩
    intro s mem i eq
    subst s
    obtain ⟨z, off⟩ := indexed i (index_mem mem)
    refine ⟨by rw [off]; rfl, ?_⟩
    intro t h
    have frozen := (beq_iff_eq.1 (Bool.and_eq_true_iff.1 h).2).symm.trans off
    unfold keptStep
    rw [frozen]
    exact off
  · intro s mem i eq
    subst s
    have h := index_mem mem
    obtain ⟨z, offset⟩ := indexed i h
    obtain ⟨_, _, held⟩ := (each i h).2 z offset
    exact position laws sound well after covered folds (entry_reads a.entry d well past entries)
      held offset (each i h).1 i rfl

end Kernel.LedAlike
