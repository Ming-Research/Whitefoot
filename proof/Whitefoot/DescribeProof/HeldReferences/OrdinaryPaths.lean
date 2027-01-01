module

public import Whitefoot.DescribeProof.HeldReferences.Access
public import Whitefoot.DescribeProof.HeldReferences.Formed
public import Whitefoot.RowActsStatements.Writes

/-! # Paths from an ordinary root to a writable target [REF-2] -/

@[expose] public section

namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Extend StateProof.Growing ReferencesSelect

variable {σ : StateSetting} {S : State σ} {v : SValuation} {a : ArrivalAt σ}
  {A : Place → σ.Ty → Prop} {track : String → Prop} {t : RefTarget} {h : Held} {ty : σ.Ty}

/-- The ordinary root contributes one starting place. A word outside
the aligned places could only have come from a read-only formal. -/
theorem ordinary_target_paths (laws : StateLaws σ) (cover : CoversUnder σ S a v)
    (al : AliveWith σ S v a A track) (ordinary : S.formal? t.root = none)
    (writes : t.writable = true) (target : targetAt σ S v a.store t h ty = true)
    (spots : ∀ x ∈ h.typedPlaces ty, Reached σ a.store A x.1 x.2 ∨
      (Wordlike σ a.store A x.1 ∧ ReadOnly S t.root)) :
    ∀ x ∈ h.typedPlaces ty, ∃ u ∈ rootPlaces S a t.root, LedFrom σ a.store u.1 u.2 x.1 x.2 := by
  obtain ⟨p, ver, base, parent, hp, hr, _, ht, hb, way⟩ := targetAt_open target (writable_ordinary writes)
  have stand := stand_of cover hp hr ht hb
  have place : a.place t.root = some p := by rw [← cover.2.1, hp]
  have spot := (al.root t.root ver p base (mem_of_lookup _ hr) ordinary place ht).2
  intro x hx
  refine ⟨(p, base), by simp [rootPlaces, hr, ht, ordinary, place], ?_⟩
  rcases spots x hx with reached | ⟨_, d, formal, _⟩
  · refine aligned_leads laws al.aligned spot reached ?_
    have inside : Inside S t p parent x.1 := by
      cases h with
      | owned _ => cases hx
      | ref q ks =>
        rw [List.mem_singleton.1 hx]
        exact way_inside stand way
      | range b es ks => exact (way.2.each x.1 (places_held hx)).2
    obtain ⟨y, mem, above⟩ := (inside_iff stand).1 inside
    have proj : S.projectionOf t.root = none := by unfold State.projectionOf; rw [ordinary]; rfl
    rw [proj] at hb
    obtain rfl : Held.ref p = parent := Option.some.inj hb
    rw [List.mem_singleton.1 mem] at above
    exact above
  · rw [ordinary] at formal
    cases formal

/-- A saved selection supplies the same paths before either write.
No validity of its holder after the edit is needed. -/
theorem Settled.ordinary_paths (laws : StateLaws σ) (cover : CoversUnder σ S a v)
    (al : AliveWith σ S v a A track) (ordinary : S.formal? t.root = none)
    (writes : t.writable = true) (settled : Settled σ S v a.store A t h ty) :
    ∀ x ∈ h.typedPlaces ty, ∃ u ∈ rootPlaces S a t.root, LedFrom σ a.store u.1 u.2 x.1 x.2 := by
  apply ordinary_target_paths laws cover al ordinary writes settled.at_
  intro x mem
  rcases settled.places x mem with spot | word
  · exact .inl (reached_mem spot)
  · exact .inr ⟨word.beside, (settled.word x mem word.beside).readOnly writes⟩

end Kernel.DescribeProof.HeldReferences
