module

public import Whitefoot.StateProof.Header.OverlaySteps

@[expose] public section

namespace Kernel
namespace StateProof
namespace HeaderPlaces

variable {σ : StateSetting}

/-- An absent child can emit a marker, but cannot select another child. -/
private theorem absent_path (idx : String → Option Int) (o : ObservationPath) (base : Path) (ty : σ.Ty)
    (part : ObservedPart) (mem : part ∈ observePath σ idx o base ty none false) : part.path = base := by
  cases o with
  | nil => rw [observe_nil, List.mem_singleton] at mem; subst part; rfl
  | cons s rest =>
    cases s with
    | payload v f =>
      rw [step_payload] at mem
      rcases List.mem_cons.1 mem with rfl | mem
      · rfl
      split at mem <;> cases mem
    | field f =>
      cases hf : σ.field ty f with
      | none => rw [step_field_none idx f rest base ty _ _ hf, List.mem_singleton] at mem; subst part; rfl
      | some e =>
        obtain ⟨k, el⟩ := e
        rw [step_field idx f rest base ty el k _ _ hf] at mem
        obtain rfl := List.mem_singleton.1 mem
        rfl
    | group sel => cases sel <;> simp [observePath] at mem <;> subst part <;> rfl
    | _ => simp [observePath] at mem <;> subst part <;> rfl

private theorem short_above {w a : Owned} {base : Path} (here : w.at? base = some a) :
    ∀ p : Path, p.length ≤ 2 → HasAbove w (base ++ p).dropLast := by
  have atBase : HasAbove w base.dropLast := (HasAbove.of_value here).above (List.dropLast_prefix _)
  exact fun p len => by
    match p, len with
    | [], _ => simpa using atBase
    | [i], _ => rw [List.dropLast_concat]; exact .of_value here
    | [i,j], _ =>
      unfold HasAbove
      rw [List.dropLast_append_of_ne_nil (show [i,j] ≠ [] by simp), show [i,j].dropLast = [i] by rfl,
        List.dropLast_concat, here]
      rfl

/-- Even a failed selection starts its last step at an occupied value.
An element step may traverse two physical indices. -/
theorem observed_above (laws : StateLaws σ) (idx : String → Option Int) (w : Owned)
    (o : ObservationPath) (base : Path) (ty : σ.Ty) (a : Owned) (pj : Bool) (here : w.at? base = some a) :
    ∀ part ∈ observePath σ idx o base ty (some a) pj, HasAbove w part.path.dropLast := by
  induction o generalizing base ty a pj with
  | nil =>
    have short := short_above here
    have atBase := (HasAbove.of_value here).above (List.dropLast_prefix _)
    intro part mem
    cases pj with
    | false => rw [observe_nil, List.mem_singleton] at mem; subst part; exact atBase
    | true =>
      cases he : σ.element ty with
      | none =>
        simp [observePath, he] at mem
        subst part
        exact atBase
      | some el =>
        rw [observe_elements idx base ty el a he] at mem
        obtain ⟨k, _, rfl⟩ := List.mem_map.1 mem
        exact short [k] (Nat.le_succ 1)
  | cons s rest ih =>
    have short := short_above here
    have atBase := (HasAbove.of_value here).above (List.dropLast_prefix _)
    have words : ∀ q, ∀ x ∈ layoutWords σ pj base ty (some a) q, HasAbove w x.path.dropLast := by
      intro q x hx
      cases pj with
      | true => cases hx
      | false =>
        simp only [layoutWords, Bool.false_eq_true, ite_false] at hx
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
        exact short p (Nat.le_trans ((laws.layout_flat ty a q).1 p hp) (by decide))
    have under : ∀ p : Path, p.length ≤ 2 → ∀ el : σ.Ty,
        ∀ x ∈ observePath σ idx rest (base ++ p) el (a.at? p) false, HasAbove w x.path.dropLast := by
      intro p len el x hx
      cases hc : a.at? p with
      | none =>
        rw [hc] at hx
        rw [absent_path idx rest _ _ _ hx]
        exact short p len
      | some c =>
        rw [hc] at hx
        have got : w.at? (base ++ p) = some c := by rw [rel_at?_append, here, Option.bind_some, hc]
        exact ih _ el c false got x hx
    have slot : ∀ k el, ∀ x ∈ observePath σ idx rest (base ++ slotAt σ pj ty k) el
        (a.at? (slotAt σ pj ty k)) false, HasAbove w x.path.dropLast := by
      intro k el
      apply under
      cases pj with
      | true => exact Nat.le_succ 1
      | false =>
        change (σ.toRelSetting.slotPath ty k).length ≤ 2
        unfold RelSetting.slotPath
        rw [List.length_append]
        exact Nat.succ_le_succ (laws.layout_flat ty a (.slot 0)).2
    have tail : ∀ pos el, ∀ x ∈ slotTail base pos (fun k =>
        observePath σ idx rest (base ++ slotAt σ pj ty k) el (a.at? (slotAt σ pj ty k)) false),
        HasAbove w x.path.dropLast := by
      intro pos el x hx
      cases pos with
      | none => obtain rfl := List.mem_singleton.1 hx; exact atBase
      | some k =>
        rcases List.mem_cons.1 hx with rfl | hx
        · exact atBase
        exact slot k el x hx
    have index : ∀ z, ∀ x ∈ observePath σ idx (.index z :: rest) base ty (some a) pj,
        HasAbove w x.path.dropLast := by
      intro z x hx
      cases he : σ.element ty with
      | none =>
        rw [step_index_none idx z rest base ty _ _ he, List.mem_singleton] at hx
        subst x
        exact atBase
      | some el =>
        rw [step_index idx z rest base ty el _ _ he] at hx
        rcases List.mem_append.1 hx with hx | hx
        · exact words _ x hx
        exact tail _ el x hx
    intro x hx
    cases s with
    | missing => rw [observe_missing, List.mem_singleton] at hx; subst x; exact atBase
    | field f =>
      cases hf : σ.field ty f with
      | none =>
        rw [step_field_none idx f rest base ty _ _ hf, List.mem_singleton] at hx
        subst x
        exact atBase
      | some e =>
        obtain ⟨k, el⟩ := e
        rw [step_field idx f rest base ty el k _ _ hf] at hx
        exact under [k] (Nat.le_succ 1) el x hx
    | payload v f =>
      rw [step_payload] at hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact atBase
      split at hx
      · next vs k el _ _ =>
        split at hx
        · exact under [k] (Nat.le_succ 1) el x hx
        · cases hx
      · cases hx
    | index z => exact index z x hx
    | measure m =>
      cases pj with
      | true => rw [step_length, List.mem_singleton] at hx; subst x; exact atBase
      | false =>
        rw [step_measure] at hx
        rcases List.mem_append.1 hx with hx | hx
        · exact words _ x hx
        obtain rfl := List.mem_singleton.1 hx
        change HasAbove w (base ++ (σ.measurePath ty a m).getD []).dropLast
        cases hm : σ.measurePath ty a m with
        | none => exact short [] (by decide)
        | some p =>
          exact short p (Nat.le_trans ((laws.layout_flat ty a (.measure m)).1 p
            (by simp [layoutPaths, hm])) (by decide))
    | every =>
      rw [step_every] at hx
      rcases List.mem_append.1 hx with hx | hx
      · exact words _ x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact atBase
      obtain ⟨_, _, hx⟩ := List.mem_flatMap.1 hx
      exact index _ x hx
    | group sel =>
      rw [step_group] at hx
      rcases List.mem_append.1 hx with hx | hx
      · cases sel with
        | interval => cases hx
        | _ => exact words _ x hx
      split at hx
      · obtain rfl := List.mem_singleton.1 hx; exact atBase
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact atBase
        obtain ⟨k, _, hx⟩ := List.mem_flatMap.1 hx
        have stored : x ∈ storedParts σ idx rest base ty (some a) pj k → HasAbove w x.path.dropLast := by
          intro mem
          cases he : σ.element ty with
          | none =>
            rw [stored_none idx rest base ty _ _ k he, List.mem_singleton] at mem
            subst x
            exact atBase
          | some el =>
            rw [stored_some idx rest base ty el _ _ k he] at mem
            exact tail _ el x mem
        cases sel with
        | interval => exact index _ x hx
        | _ => exact stored hx

theorem overlay_clear (laws : StateLaws σ) {cs : List ChangedPlace} (ok : cs.any ChangedPlace.everyValue = false)
    {pj : Bool} {ty : σ.Ty} {o y x : Owned}
    (ends : DiffersAt (namedAt σ cs pj ty) (roomsAt σ cs pj ty) o y)
    {p : Path} (above : HasAbove x p.dropLast) (hy : y.unmapped p = true) (hx : x.unmapped p = true) :
    (headerOverlay σ pj o x ty cs).unmapped p = true := by
  have laid := overlay_differs (σ := σ) pj o x ty cs
  have closed := named_closed (σ := σ) cs pj ty
  refine unmapped_iff.2 fun q r eq ne m hm => ?_
  by_cases n : namedAt σ cs pj ty (tagsTo (some o) q)
  · have named : namedAt σ cs pj ty (tagsTo (some (headerOverlay σ pj o x ty cs)) q) := by
      rcases laid.listed_or_tags closed q with both | same
      · exact both.2
      · rwa [← same]
    have up : HasAbove x q := above.above (by rw [eq, List.dropLast_append_of_ne_nil ne]; exact List.prefix_append _ _)
    have reach : ReachesWithKeys (headerOverlay σ pj o x ty cs) q := by
      cases q with
      | nil => exact .nil _
      | cons i t => exact setAt_reaches (Owned.setAt_of_at? t _ i _ hm)
    have compatible : CompatibleKeys y x q := by
      intro a i pre s hs
      obtain ⟨t, ht⟩ := pre
      exact absurd hs (unmapped_iff.1 hy a (i :: (t ++ r))
        (by rw [eq, ← ht, List.append_assoc, List.append_assoc]; rfl) (List.cons_ne_nil _ _) s)
    have takes := (overlay_matched laws ok pj o x ty).1
    have copy := takes q named (matched_of_compatible closed ends laid takes reach up compatible) up
    exact unmapped_iff.1 hx q r eq ne m (copy.symm.trans hm)
  · obtain ⟨s, hs⟩ := (ends.map_at closed q n).1 ((laid.map_at closed q n).2 ⟨m, hm⟩)
    exact unmapped_iff.1 hy q r eq ne s hs

/-- The common comparison for both the observations at a header and the
paths outside a call's effects. If the list names the root, the overlay is
already the store. Otherwise the four contents can be followed below it. -/
theorem overlay_of_differs (laws : StateLaws σ) {cs : List ChangedPlace}
    (ok : cs.any ChangedPlace.everyValue = false) {pj : Bool} {ty : σ.Ty} {o y : Owned} (x : Owned)
    (ends : DiffersAt (namedAt σ cs pj ty) (roomsAt σ cs pj ty) o y) :
    headerOverlay σ pj o x ty cs = x ∨
      Overlays (namedAt σ cs pj ty) (roomsAt σ cs pj ty) o y x (headerOverlay σ pj o x ty cs) := by
  obtain ⟨takes, roomy⟩ := overlay_matched laws ok pj o x ty
  have laid := overlay_differs (σ := σ) pj o x ty cs
  by_cases out : namedAt σ cs pj ty []
  · left
    simpa [Owned.at?] using takes [] out (fun q i h => by simp at h) (.nil _)
  · refine .inr ⟨out, ends, laid, ?_, ?_, headerOverlay_mix pj o x ty cs⟩
    · intro p compatible name reach above
      exact takes p name (matched_of_compatible (named_closed _ _ _) ends laid takes reach above compatible) above
    · intro p compatible hp hp' t ps qs name reach hz hx
      exact roomy p hp hp' t ps qs name
        (matched_of_compatible (named_closed _ _ _) ends laid takes reach (.of_value hx) compatible) hz hx

/-- Where the content `y` differs from `o` only at the listed places and is
observed as `x`, so is the overlay of `o` that takes those places from `x`. -/
theorem overlay_observed (laws : StateLaws σ) {cs : List ChangedPlace} (ok : cs.any ChangedPlace.everyValue = false)
    {pj : Bool} {ty : σ.Ty} {o y : Owned} (x : Owned)
    (ends : DiffersAt (namedAt σ cs pj ty) (roomsAt σ cs pj ty) o y) (idx : String → Option Int)
    {region : ObservationPath} (divides : Divides region) (base : Path)
    (count : pj = true → (σ.element ty).isSome = true ∧ y.partCount = x.partCount)
    (same : observePath σ idx region base ty (some y) pj = observePath σ idx region base ty (some x) pj)
    (clear : ClearParts true (some y) base (observePath σ idx region base ty (some y) pj)) :
    observePath σ idx region base ty (some (headerOverlay σ pj o x ty cs)) pj =
      observePath σ idx region base ty (some x) pj := by
  rcases overlay_of_differs laws ok x ends with whole | parts
  · rw [whole]
  · exact (observe_blend idx laws (overlays_blend laws ok) region divides pj base ty y x _ count
      ⟨_, _, o, .root cs pj ty, parts⟩ same clear).trans same

end HeaderPlaces
end StateProof
end Kernel
