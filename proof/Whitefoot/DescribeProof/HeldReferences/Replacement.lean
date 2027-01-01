module

public import Whitefoot.DescribeProof.HeldReferences.Alive
public import Whitefoot.DescribeProof.ClauseReads.Shape
public import Whitefoot.DescribeStatements.References
public import Whitefoot.StateProof.Writes.Contents

/-! # Typed replacement in a captured referent [OP-11] -/

@[expose] public section

namespace Kernel.DescribeProof

open StateProof StateProof.Writes ReferencesSelect

variable {σ : StateSetting}

namespace OwnWriteTyped

/-- A value of its type at a place is one of it still where a part that steps of the type
lead to is replaced by a value of the part's type. -/
theorem put_typed (laws : StateLaws σ) {s t : Store} {u : Place} {q : Path} {h : Held} {w : Owned} {tu tq : σ.Ty}
    (put : s.put (u.below q) (some h) = some t) (old : ownedAt s u = some w) (typed : σ.typed w tu = true)
    (there : (ownedAt s (u.below q)).isSome = true) (way : TypeLeads σ (tagsAt s u) tu q tq)
    (part : typedHeld σ h tq = true) (owned : ∃ x, h = .owned x) :
    ∃ w', t.get? u = some (.owned w') ∧ σ.typed w' tu = true := by
  obtain ⟨x, rfl⟩ := owned
  have typedX : σ.typed x tq = true := (Bool.and_eq_true_iff.1 part).2
  rw [tagsAt_owned old] at way
  have there : (ownedAt s ⟨u.root, u.path ++ q⟩).isSome = true := there
  rw [ownedAt_suffix, old, Option.bind_some] at there
  rcases store_written (s := s) (t := t) (r := u.root) (path := u.path) (q := q) put with
    ⟨rfl, new⟩ | ⟨v, v', ne, gv, gv', set⟩
  · rcases leads_first way with ⟨_, rfl⟩ | ⟨t', u', mid, eq, step, _⟩
    · exact ⟨x, new, typedX⟩
    · exact absurd (List.append_eq_nil_iff.1 eq.symm).1 (typeStep_ne_nil step)
  · have eq : ownedAt s u = some v := by
      rw [ownedAt_eq]
      exact congrArg ownedOf gv
    obtain rfl := Option.some.inj (old.symm.trans eq)
    exact ⟨v', gv', laws.part_replaced w x v' tu tq q typed way there typedX set⟩

end OwnWriteTyped

namespace HeldReferences

/-- Change the store one selected place at a time. A run keeps its
original order and bounds, including when it is empty. -/
theorem referent_move {s t : Store} {ty : σ.Ty} {h : Held} (was : ReferentThere σ s ty h)
    (each : ∀ x ∈ h.typedPlaces ty, ∀ w, ownedAt s x.1 = some w → typedHeld σ (.owned w) x.2 = true →
      ∃ w', ownedAt t x.1 = some w' ∧ typedHeld σ (.owned w') x.2 = true) :
    ReferentThere σ t ty h := by
  obtain ⟨w, cap, typed⟩ := was
  cases h with
  | owned _ => exact nomatch (show (none : Option Owned) = some w from cap)
  | ref p ks => exact each (p, ty) (List.mem_singleton.2 rfl) w cap typed
  | range b es ks =>
    obtain ⟨distinct, below, el, elem, values⟩ := typed
    refine ⟨projectRange t es, rfl, distinct, below, el, elem, ?_⟩
    intro p mem
    obtain ⟨x, at_, ok⟩ := values p mem
    exact each (p, el) (List.mem_flatMap.2 ⟨el, by rw [elem]; exact List.mem_singleton.2 rfl,
      List.mem_map.2 ⟨p, mem, rfl⟩⟩) x at_ ok

/-- The replacement need only be an occupied, owned part when a
surviving referent actually contains the write. In particular, a write
to a reference binding beside it need not store an owned value. -/
theorem referent_put (laws : StateLaws σ) {s t : Store} {ty tp : σ.Ty} {h : Held} {p : Place}
    {A : Place → σ.Ty → Prop} {y : Option Held} (aligned : Aligned σ s A)
    (placed : ∀ x ∈ h.typedPlaces ty, Placed σ s A x) (was : ReferentThere σ s ty h)
    (led : Reached σ s A p tp) (put : s.put p y = some t) (spared : Spares p y (some h))
    (part : ∀ x ∈ h.typedPlaces ty, x.1.covers p = true →
      (ownedAt s p).isSome = true ∧ ∃ z, y = some (.owned z) ∧ typedHeld σ (.owned z) tp = true) :
    ReferentThere σ t ty h := by
  refine referent_move was ?_
  intro x mem w old typed
  by_cases over : x.1.covers p = true
  · obtain ⟨there, z, rfl, ok⟩ := part x mem over
    rcases placed x mem with at_ | word
    · obtain ⟨q, rfl, way⟩ := aligned_leads laws aligned at_ led over
      obtain ⟨w', get, holds⟩ := OwnWriteTyped.put_typed laws put old (typed_of_typedHeld typed) there way ok ⟨z, rfl⟩
      exact ⟨w', ownedAt_some get, typedHeld_of_typed laws holds⟩
    · rw [word.beside p tp led] at over
      cases over
  · have off : p.covers x.1 = false := Bool.eq_false_iff.2 fun above => by
      have eq := spared.held h rfl x.1 (places_held mem) above
      exact over (by rw [eq, covers_self])
    have apart : p.overlaps x.1 = false := by simp [Place.overlaps, off, over]
    exact ⟨w, (ownedAt_put put apart).trans old, typed⟩

end HeldReferences

end Kernel.DescribeProof
