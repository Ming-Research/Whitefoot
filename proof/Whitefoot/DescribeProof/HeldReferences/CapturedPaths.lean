module

public import Whitefoot.DescribeProof.HeldReferences.OrdinaryPaths
public import Whitefoot.DescribeProof.HeldReferences.Settle
public import Whitefoot.StateProof.Selections

/-! # Paths from the physical capture of a writable parameter [REF-2] -/

@[expose] public section

namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Growing StateProof.Extend ReferencesSelect

variable {σ : StateSetting}

/-- A captured range has an element type even when it names no places. -/
theorem held_place_type {s : Store} {h : Held} {ty : σ.Ty} (there : ReferentThere σ s ty h)
    {p : Place} (mem : p ∈ heldPlaces h) : ∃ el, (p, el) ∈ h.typedPlaces ty := by
  cases h with
  | owned _ => cases mem
  | ref q ks =>
    rw [List.mem_singleton.1 mem]
    exact ⟨ty, List.mem_cons_self⟩
  | range b es ks =>
    obtain ⟨_, _, _, _, el, he, _⟩ := there
    refine ⟨el, List.mem_flatMap.2 ⟨el, ?_, List.mem_map.2 ⟨p, mem, rfl⟩⟩⟩
    rw [he]
    exact List.mem_cons_self

/-- The physical parent used for selection agrees with the entry
capture on places, even if a single reference omits selector keys. -/
theorem captured_parent {S : State σ} {v : SValuation} {a : ArrivalAt σ}
    (cover : CoversUnder σ S a v) (rooted : S.formalsRooted = true)
    {root ver : String} {d : FormalReads} (formal : S.formal? root = some d)
    {p : Place} {parent cap : Held} (hp : v.place root = some p) (hr : S.rootVer root = some ver)
    (hb : parentIn (evalAll σ v S) (S.projectionOf root) p = some parent)
    (captured : a.capture d = some cap) : heldPlaces parent = heldPlaces cap := by
  have content := (capture_held cover rooted (mem_of_lookup _ hr) formal).trans captured
  rw [projection_of_formal formal] at hb
  cases mode : d.mode with
  | some m =>
    rw [mode] at hb
    have eq : cap = parent := Option.some.inj (content.symm.trans hb)
    rw [eq]
  | none =>
    obtain ⟨q, g, ty, place, value, _, typed⟩ := formal_captured cover (mem_of_lookup _ hr) formal
    rw [cover.2.1, place] at hp
    have samePlace : p = q := (Option.some.inj hp).symm
    subst samePlace
    have sameHeld_ : g = cap := Option.some.inj (value.symm.trans content)
    subst sameHeld_
    rw [mode] at hb typed
    have eq : Held.ref p = parent := Option.some.inj hb
    rw [← eq]
    cases g with
    | owned _ => cases typed
    | range _ _ _ => simp [captureTyped] at typed
    | ref z ks =>
      simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at typed
      rw [typed.1.2]
      rfl

/-- Use the actual typed capture before the edit. A read-only word
cannot supply a target on this parameter's declared write path. -/
theorem Settled.captured_paths {S : State σ} {v : SValuation} {a : ArrivalAt σ}
    (laws : StateLaws σ) (cover : CoversUnder σ S a v) (rooted : S.formalsRooted = true)
    {A : Place → σ.Ty → Prop} (aligned : Aligned σ a.store A)
    {t : RefTarget} {h : Held} {ty : σ.Ty} (settled : Settled σ S v a.store A t h ty)
    (free : t.writable = true) {d : FormalReads} (formal : S.formal? t.root = some d)
    (writes : d.writes ≠ []) {cap : Held} {base : σ.Ty} {k : String}
    (captured : a.capture d = some cap) (version : S.rootVer t.root = some k)
    (typed : S.tyOf k = some base) (there : ReferentThere σ a.store base cap)
    (placed : ∀ x ∈ cap.typedPlaces base, Placed σ a.store A x) :
    ∀ x ∈ h.typedPlaces ty, ∃ y ∈ rootPlaces S a t.root, LedFrom σ a.store y.1 y.2 x.1 x.2 := by
  obtain ⟨p, ver, bt, parent, hp, hr, _, ht, hb, way⟩ := targetAt_open settled.at_ settled.fixed.noLength
  have stand := stand_of cover hp hr ht hb
  have same := captured_parent cover rooted formal hp hr hb captured
  intro x hx
  have reached : Reached σ a.store A x.1 x.2 := by
    rcases settled.places x hx with place | word
    · exact reached_mem place
    obtain ⟨other, found, empty⟩ := (settled.word x hx word.beside).readOnly free
    obtain rfl := Option.some.inj (formal.symm.trans found)
    exact False.elim (writes empty)
  have inside : Inside S t p parent x.1 := by
    cases h with
    | owned _ => cases hx
    | ref q ks =>
      rw [List.mem_singleton.1 hx]
      exact way_inside stand way
    | range b es ks => exact (way.2.each x.1 (places_held hx)).2
  obtain ⟨y, mem, above⟩ := (inside_iff stand).1 inside
  rw [same] at mem
  obtain ⟨el, hy⟩ := held_place_type there mem
  have roots : rootPlaces S a t.root = cap.typedPlaces base := by
    simp [rootPlaces, version, typed, formal, captured]
  refine ⟨(y, el), by rw [roots]; exact hy, ?_⟩
  rcases placed _ hy with place | word
  · exact aligned_leads laws aligned place reached above
  exact False.elim (Bool.eq_false_iff.1 (word.beside _ _ reached) above)

end Kernel.DescribeProof.HeldReferences
