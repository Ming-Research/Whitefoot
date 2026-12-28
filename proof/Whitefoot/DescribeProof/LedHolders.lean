import Whitefoot.DescribeProof.LedIndirect
import Whitefoot.StateProof.Bounds.Contents

/-!
# A binding holding an indirect offset's reference (#2191)

A whole read and the version holding it differ by one step in the
search for targets. Both searches have room for every older node.
-/

namespace Kernel.LedAlike

open StateProof StateProof.Growing StateProof.Extend

variable {σ : StateSetting} {st : State σ} {a : ArrivalAt σ} {v : SValuation}
  {ref root ver : String} {p : Place}

theorem known_same (well : st.WellFormed = true) :
    ∀ (d : Nat) (pre : List (SNode σ)) (node : SNode σ) (older : List (SNode σ)),
      st.nodes = pre ++ node :: older → older.length < d → ∀ k, older.length < k →
        st.targetsKnown k node.name = st.targetsKnown (k + 1) node.name
  | 0, _, _, _, _, lt, _, _ => absurd lt (Nat.not_lt_zero _)
  | d + 1, pre, node, older, split, lt, k, enough => by
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have mem : node ∈ st.nodes := by rw [split]; exact List.mem_append_right _ List.mem_cons_self
    have before := (wf_parts well).2.1
    rw [split] at before
    have reads := (readsOlder_cons (readsOlder_suffix pre before)).1
    have reach : ∀ x ∈ node.reads, st.targetsKnown k x = st.targetsKnown (k + 1) x := by
      intro x hx
      obtain ⟨m, found, rfl⟩ := reads x hx
      obtain ⟨left, right, cut⟩ := List.append_of_mem found
      have smaller : right.length < older.length := by rw [cut, List.length_append, List.length_cons]; omega
      exact known_same well d (pre ++ node :: left) m right (by simp [split, cut]) (by omega) k (by omega)
    unfold State.targetsKnown
    rw [wf_canon well node mem, node?_of_mem (wf_parts well).1 mem]
    obtain ⟨nm, kind, ty⟩ := node
    dsimp only
    split
    · rfl
    · rfl
    · exact reach _ List.mem_cons_self
    · exact reach _ List.mem_cons_self
    · exact reach _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
    · next j ins =>
      have eq : ins.all (st.targetsKnown k) = ins.all (st.targetsKnown (k + 1)) := by
        apply Bool.eq_iff_iff.mpr
        rw [List.all_eq_true, List.all_eq_true]
        exact ⟨fun h x hx => (reach x hx).symm.trans (h x hx), fun h x hx => (reach x hx).trans (h x hx)⟩
      rw [eq]
    · rfl

theorem known_next (well : st.WellFormed = true) (x : String) (has : st.has (st.canon x) = true) :
    st.placesKnown x = st.targetsKnown (st.nodes.length + 1) x := by
  obtain ⟨n, mem, name⟩ := node_of_has has
  obtain ⟨pre, older, split⟩ := List.append_of_mem mem
  have lt : older.length < st.nodes.length := by rw [split, List.length_append, List.length_cons]; omega
  have via : ∀ k, st.targetsKnown k n.name = st.targetsKnown k x := by
    intro k
    cases k with
    | zero => rfl
    | succ k => unfold State.targetsKnown; rw [wf_canon well n mem, name]
  unfold State.placesKnown
  rw [← via, ← via (st.nodes.length + 1)]
  exact known_same well _ pre n older split lt _ lt

/-- The type and content are read from the same binding that is valid
at this cut. A different binding with an equal address is unnecessary. -/
theorem bound_offset (laws : StateLaws σ) (well : st.WellFormed = true)
    (types : TypesAt st v a) (mem : (root, ver) ∈ st.roots) (here : a.place root = some p)
    (valid : σ.refValid a.history p.root = true) (known : st.placesKnown ref = true)
    (source : Bounds.ReadsAt st ver [] (st.canon ref)) : OffsetReferent st v a ref := by
  intro h t rty content type refers
  have hv : st.has ver = true := has_of_isVer ((wellFormed_iff.1 well).rootsVer _ mem)
  obtain ⟨ty, ht⟩ := tyOf_of_has hv
  obtain ⟨n, hn, name, _, path, eq⟩ := Bounds.reads_value laws v well source ht
  have at_ : contentIn (evalAll σ v st) ver = some h := filter_some_eq (eq.symm.trans content)
  have nodeTy := tyOf_of_mem (wf_parts well).1 hn
  rw [name, type] at nodeTy
  have same : ty = t := Option.some.inj (path.trans nodeTy.symm)
  subst ty
  apply types root ver p h t rty mem here valid at_ ht refers
  rcases source with ⟨_, value⟩ | read
  · rcases Bounds.valueOf_cases value with ⟨x, u, found, alias⟩ | read
    · have lookup := node?_of_mem (wf_parts well).1 found
      dsimp only at lookup
      rw [known_next well ver (by rw [canon_of_has well hv]; exact hv), State.targetsKnown,
        canon_of_has well hv, lookup]
      have via : ∀ k, st.targetsKnown k x = st.targetsKnown k ref := by
        intro k
        cases k with
        | zero => rfl
        | succ k => unfold State.targetsKnown; rw [alias]
      exact (via st.nodes.length).trans known
    · obtain ⟨u, found⟩ := read
      have lookup := node?_of_mem (wf_parts well).1 found
      dsimp only at lookup
      rw [known_next well ref (has_of_tyOf type), State.targetsKnown, lookup] at known
      exact known
  · obtain ⟨u, found⟩ := read
    have lookup := node?_of_mem (wf_parts well).1 found
    dsimp only at lookup
    rw [known_next well ref (has_of_tyOf type), State.targetsKnown, lookup] at known
    exact known

end Kernel.LedAlike
