module

public import Whitefoot.StateProof.Join
public import Whitefoot.DescribeProof.LedSupplied

/-!
# Offsets obtained from a measure or a run length (#2191)

An older node selected by addSame has the same operation and type.
The operation fixes the width and signedness. The filter on the node
supplies the remaining range check even for a reused measurement.
-/

@[expose] public section


namespace Kernel.LedAlike

open StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend DescribeProof.RootTypes

variable {σ : StateSetting} {st : State σ} {v : SValuation} {i : String}

def CountsFit (σ : StateSetting) : Prop :=
  ∀ z : Int, inRange 64 false z = true → σ.typed (.int 64 false z) (σ.int 64 false) = true

theorem count_typed (laws : StateLaws σ) (counts : CountsFit σ) (well : st.WellFormed = true)
    {op : SVal} (mem : (⟨st.canon i, .val op, σ.int 64 false⟩ : SNode σ) ∈ st.nodes)
    (kind : (∃ x m, op = .measure x m) ∨ ∃ x, op = .extent x) :
    ValueTyped st v i := by
  intro h ty content type
  have ranged := JoinCovered.content_ranged well mem rfl content
  have actual : ∃ z, h = .owned (.int 64 false z) := by
    rcases kind with ⟨x, m, rfl⟩ | ⟨x, rfl⟩
    · obtain ⟨_, _, z, _, _, _, same⟩ := measure_content (v := v) well mem (by rw [content]; rfl)
      exact ⟨z, Option.some.inj (content.symm.trans same)⟩
    · obtain ⟨_, _, _, _, same⟩ := extent_content well mem content
      exact ⟨_, same⟩
  obtain ⟨z, rfl⟩ := actual
  have eq : st.tyOf (st.canon i) = some (σ.int 64 false) := tyOf_of_mem (wf_parts well).1 mem
  cases eq.symm.trans type
  exact typedHeld_of_typed laws (counts z (laws.count_range z ranged))

theorem measured_typed (laws : StateLaws σ) (counts : CountsFit σ) {W : State σ} {x m : String}
    (canon : ∀ n ∈ W.nodes, W.canon n.name = n.name)
    (new : W.has i = false) (free : W.aliases.lookup i = none) (apart : ∀ y, i ≠ entryVerName y)
    (next : (W.measureOf i x m).WellFormed = true) :
    ValueTyped (W.measureOf i x m) v i := by
  cases type : W.tyOf (W.canon x) with
  | none =>
    have same : W.measureOf i x m = W := by
      unfold State.measureOf
      dsimp only
      rw [type]
    rw [same]
    intro h ty _ ht
    rw [canon_of_free free] at ht
    exact absurd (has_of_tyOf ht) (by rw [new]; decide)
  | some ty =>
    let S := W.addSame i (.measure (W.canon x) m) (σ.int 64 false)
    have mem := (addSame_spec laws canon new free apart (.measure (W.canon x) m) (σ.int 64 false)).2
    have facts : RelsAdded S (σ.fullMeasureFacts ty m (.name (W.canon x)) (.name (S.canon i))).zipIdx
        .measure (W.measureOf i x m) := by
      unfold State.measureOf
      dsimp only
      rw [type]
      exact foldl_relsAdded (src := .measure) (fun s r j => ⟨_, rfl⟩) _ _
    refine count_typed laws counts next (op := .measure (W.canon x) m) ?_ (.inl ⟨_, _, rfl⟩)
    rw [facts.nodes, canon_of_aliases facts.aliases]
    exact mem

theorem measured_result (laws : StateLaws σ) (counts : CountsFit σ) {act : Act σ}
    (well : st.WellFormed = true) (formed : act.formedIn st = true)
    (result : atomResult act = some i) (next : (st.perform act).WellFormed = true)
    (measure : match act with
      | .measureAt .. | .measureThrough .. | .lengthOf .. => True
      | _ => False) : ValueTyped (st.perform act) v i := by
  have fresh := gives_fresh formed (producer laws (wellFormed_iff.1 well) formed result).1
    (by rintro _ _ _ rfl; cases result)
  obtain ⟨hy, ne⟩ := measuredName_apart laws st i
  cases act with
  | measureAt name root path m =>
    cases result
    have N := readMeasured_named laws (readable_of_wf well) hy.new hy.free
      (measuredName_ne_entry st i) root path m
    exact measured_typed laws counts (m := m) (N.canon hy.new (wf_canon well)) (N.has ne (fresh_parts fresh).1)
      ((N.aliases i ne).trans (fresh_alias fresh)) (fresh_ne_entry fresh) next
  | measureThrough name ref path m =>
    cases result
    have N := readMeasuredThrough_named laws (readable_of_wf well) hy.new hy.free
      (measuredName_ne_entry st i) ref path m
    exact measured_typed laws counts (m := m) (N.canon hy.new (wf_canon well)) (N.has ne (fresh_parts fresh).1)
      ((N.aliases i ne).trans (fresh_alias fresh)) (fresh_ne_entry fresh) next
  | lengthOf name ref =>
    cases result
    exact count_typed laws counts next (addSame_spec laws (wf_canon well) (fresh_parts fresh).1
      (fresh_alias fresh) (fresh_ne_entry fresh) (.extent (st.canon ref)) (σ.int 64 false)).2 (.inr ⟨_, rfl⟩)
  | _ => cases measure

end Kernel.LedAlike
