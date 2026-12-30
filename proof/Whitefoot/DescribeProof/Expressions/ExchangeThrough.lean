import Whitefoot.DescribeProof.Expressions.ThroughFound
import Whitefoot.DescribeProof.Expressions.StaysFound
import Whitefoot.DescribeProof.Expressions.ReadsFound
import Whitefoot.DescribeProof.HeldReferences.Resolved

/-!
# The second selection across the first write [OP-11]

The physical selection uses the saved subscripts and the new store. Its
agreement with the version and the location check are separate obligations.
-/

namespace Kernel.DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.Extend HeldReferences

variable {σ : StateSetting} {S T : State σ} {v w : SValuation} {s u : Store}
  {A : Place → σ.Ty → Prop} {tg : RefTarget} {g : Held} {ty : σ.Ty} {p q : Place}

/-- A typed write strictly below an array begins with a complete slot
step. If it covers an element of that array, it is that element. -/
theorem exchange_slot (laws : StateLaws σ) (al : Aligned σ s A) {tp : σ.Ty}
    (led : HeldReferences.Reached σ s A p tp) {b : Place} (base : HeldReferences.Reached σ s A b ty)
    (elements : (σ.element ty).isSome = true) (below : b.covers p = true) (proper : b ≠ p)
    (i : Nat) (over : p.covers (b.below (σ.toRelSetting.slotPath ty i)) = true) :
    p = b.below (σ.toRelSetting.slotPath ty i) := by
  obtain ⟨d, rfl, way⟩ := aligned_reached laws al _ _ _ _ base led below
  rcases ReferencesSelect.leads_first way with ⟨rfl, _⟩ | ⟨step, tail, mid, rfl, first, _⟩
  · exact absurd (by simp [Place.below]) proper
  obtain ⟨j, rfl, _⟩ := ReferencesSelect.typeStep_slot laws first elements
  have pre := (covers_iff.1 over).2
  have same := pre.eq_of_length (Nat.le_antisymm pre.length_le (by
    simp only [Place.below, RelSetting.slotPath, List.length_append, List.length_singleton]
    omega))
  exact congrArg (fun d => (⟨b.root, d⟩ : Place)) same

/-- For a single referent OP-11 suffices. For a run the first write
cannot cover the base because a proper element covers the second place.
Only a write strictly between the base and another element remains. -/
theorem exchange_spares (settled : Settled σ S v s A tg g ty)
    {idx : String → Option Int} {path : SPath} (sel : selectedPlace σ s idx ty g path = some q)
    (safe : p.covers q = true → p = q)
    (between : ∀ b es ks, g = .range b es ks → b.toPlace.covers p = true → b.toPlace ≠ p →
      ∀ x ∈ es, p.covers x = true → p = x) (y : Held) : Spares p (some y) (some g) := by
  obtain ⟨e, shape, above⟩ := selected_below sel
  have keeps := spared_above safe above
  rcases shape with ⟨ks, rfl⟩ | ⟨b, es, ks, rfl, mem⟩
  · refine ⟨?_, by intros; contradiction, ?_, by intro h; cases h⟩
    · rintro _ rfl x hx
      rw [List.mem_singleton.1 (show x ∈ [e] from hx)]
      exact keeps
    · rintro _ rfl x hx
      rw [List.mem_singleton.1 (show x ∈ [e] from hx)]
      exact keeps
  · obtain ⟨_, _, _, _, run⟩ := targetAt_run settled.at_
    have off : p.covers b.toPlace = false := by
      refine Bool.eq_false_iff.2 fun over => ?_
      have base := (run.each e mem).1
      have eq := keeps (covers_through over base)
      exact settled.fixed.proper b es ks rfl e mem (covers_antisymm base (eq ▸ over))
    refine ⟨?_, ?_, ?_, by intro h; cases h⟩
    · rintro _ rfl x hx over
      rw [List.mem_singleton.1 (show x ∈ [b.toPlace] from hx), off] at over
      cases over
    · rintro _ _ _ eq
      cases eq
      exact off
    · rintro _ rfl x hx over
      rcases covers_comparable (run.each x hx).1 over with below | high
      · exact between b es ks rfl below (by intro eq; subst p; rw [covers_self] at off; cases off) x hx over
      · rw [off] at high
        cases high

/-- The first write preserves the selected target and the physical walk
even when the selected place itself is overwritten. -/
theorem exchange_selected (laws : StateLaws σ) (al : Aligned σ s A) {tp : σ.Ty} (led : HeldReferences.Reached σ s A p tp)
    {y : Held} (put : s.put p (some y) = some u) (safe : p.covers q = true → p = q)
    {a : ArrivalAt σ} {root old : String} {base : σ.Ty} {start : Place} {steps : Path}
    (wf : S.WellFormed = true) (write : Writes.Wrote S T a w root old base start p steps (some y))
    (memo : evalAll σ w S = evalAll σ v S) (same : w.place = v.place) (took : w.took = v.took)
    {ref : String} {path : SPath}
    (only : (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) = [tg])
    (content : contentIn (evalAll σ v S) (S.canon ref) = some g)
    (type : (S.tyOf (S.canon ref)).bind σ.referent = some ty)
    (settled : Settled σ S v s A tg g ty)
    (sel : selectedPlace σ s (contentIndex (evalAll σ v S)) ty g (path.canonical S.canon) = some q)
    (version : (if tg.capture == .plain then placeAtPath σ T w tg.root (tg.path ++ path.canonical T.canon)
      else (rangeAddress σ T w (T.rangeSource tg.root (tg.capture.source (T.canon ref)))
        (tg.capture.below ++ path.canonical T.canon)).map Prod.fst) = some q)
    (within : (tg.capture == .plain || heldWithin σ T w tg (tg.capture.source (T.canon ref))) = true) :
    (T.targetsOf T.nodes.length ref).filter (RefTarget.selected w (evalAll σ w T)) = [tg] ∧
      throughPlace σ T w u ref tg path = some q := by
  have carry : Carried S T v w :=
    ⟨wf, write.wf.wellFormed, write.rooted.adds, write.rooted.known, fun _ _ => by rw [write.rooted.canon],
      fun _ _ => by rw [memo], took, same⟩
  have known := known_of_content content
  obtain ⟨_, typed, _⟩ := Option.bind_eq_some_iff.1 type
  have has_ := has_of_tyOf typed
  obtain ⟨names, indices⟩ := known_subscripts (selectedPlace_indexed sel)
  have canon : path.canonical T.canon = path.canonical S.canon :=
    canonical_alike path fun x hx => carry.names x (names x hx)
  have one := (filter_carried carry known has_).trans only
  have chosen := (List.mem_filter.1 (show tg ∈
      (T.targetsOf T.nodes.length ref).filter (RefTarget.selected w (evalAll σ w T)) by
    rw [one]
    exact List.mem_singleton_self _)).2
  refine ⟨one, through_ways chosen (h := g) (rty := ty) ?_ ?_ ?_ version within⟩
  · rw [carry.names ref known, carry.content has_]
    exact content
  · rw [carry.names ref known, carry.type has_]
    exact type
  · rw [canon, selectedPlace_congr fun x hx => carry.index (indices x hx)]
    exact source_kept laws al led put sel (fun _ x hx _ => settled.places x hx) safe (fun h => nomatch h)

end Kernel.DescribeProof
