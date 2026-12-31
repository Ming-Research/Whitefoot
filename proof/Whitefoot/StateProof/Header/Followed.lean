module

public import Whitefoot.StateProof.Header.Overlaid

/-!
# An overlay is observed as the content it takes the listed places from (STATE-5, #2265)

A loop's header lays over the content on entering the loop, at the places the
loop writes, what the store now holds. The version on the back edge differs from the
entering content only at those places (`backedge_differs`), and what a contract
names of it is what the store holds. This file shows the same of the overlay:

- `Mix.settled` (`Differs.lean`): where the back edge's content is the store's, so is
  the overlay.
- `overlay_observed`: where the two are observed alike, so is the overlay.

`Overlays` says how the four contents stand to one another at one part. A path
of the type leads from a value to its parts (`Site`), where each part of the
overlay is the back edge's or the store's or stands so again (`overlays_blend`).
What lies between, the slot sequence of a window, may have another number of parts
in the overlay than in either, and no observation tells it.
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace HeaderPlaces

variable {σ : StateSetting} {N R : PlaceSet}

/-! ## Four contents at one part -/

/-- `y` and `z` are `o` but at the listed places, where `z` holds what `x` does. -/
structure Overlays (N R : PlaceSet) (o y x z : Owned) : Prop where
  out : ¬ N []
  ends : DiffersAt N R o y
  laid : DiffersAt N R o z
  takes : TakesAt N z x
  roomy : Roomy R z x
  mix : Mix o x z

/-- Two contents that differ from one at the listed places are one content or
sequences of one tag. -/
theorem one_or_sequences {o y z : Owned} (out : ¬ N []) (first : DiffersAt N R o y) (second : DiffersAt N R o z) :
    y = z ∨ ∃ hp t os ys zs, o = .agg hp t os ∧ y = .agg hp t ys ∧ z = .agg hp t zs := by
  by_cases seq : ∃ hp t os, o = .agg hp t os
  · obtain ⟨hp, t, os, rfl⟩ := seq
    rcases first.from_agg with h | ⟨ys, rfl, _⟩
    · exact absurd h out
    rcases second.from_agg with h | ⟨zs, rfl, _⟩
    · exact absurd h out
    exact .inr ⟨hp, t, os, ys, zs, rfl, rfl, rfl⟩
  · have plain : ∀ hp t os, o ≠ .agg hp t os := fun hp t os e => seq ⟨hp, t, os, e⟩
    exact .inl (((first.plain plain).resolve_left out).symm.trans ((second.plain plain).resolve_left out))

/-- Away from a slot sequence that may have grown they have as many parts. -/
theorem same_header {o y z : Owned} (out : ¬ N []) (fixed : ¬ R []) (first : DiffersAt N R o y)
    (second : DiffersAt N R o z) : SameHeader y z := by
  rcases one_or_sequences out first second with rfl | ⟨hp, t, os, ys, zs, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · rcases first.from_agg with h | ⟨_, e1, l1, _⟩
    · exact absurd h out
    rcases second.from_agg with h | ⟨_, e2, l2, _⟩
    · exact absurd h out
    cases e1
    cases e2
    have l1 := l1.resolve_right fun h => fixed h.1
    have l2 := l2.resolve_right fun h => fixed h.1
    exact ⟨rfl, l1.symm.trans l2⟩

/-- Their parts at an index that is no listed place are one, or differ from one
content's again. -/
theorem parts_differ {o y z : Owned} {i : Nat} (out : ¬ N []) (beside : ∀ t, z.tag? = some t → ¬ N [(some t, i)])
    (first : DiffersAt N R o y) (second : DiffersAt N R o z) :
    z.at? [i] = y.at? [i] ∨ ∃ t w v u, o.at? [i] = some w ∧ y.at? [i] = some v ∧ z.at? [i] = some u ∧
      z.tag? = some t ∧ DiffersAt (placesBelow N [(some t, i)]) (placesBelow R [(some t, i)]) w v ∧
      DiffersAt (placesBelow N [(some t, i)]) (placesBelow R [(some t, i)]) w u := by
  rcases one_or_sequences out first second with rfl | ⟨hp, t, os, ys, zs, rfl, rfl, rfl⟩
  · exact .inl rfl
  rcases first.from_agg with h | ⟨_, e1, _, one1, kids1⟩
  · exact absurd h out
  rcases second.from_agg with h | ⟨_, e2, _, one2, kids2⟩
  · exact absurd h out
  cases e1
  cases e2
  rw [at_part, at_part, at_part]
  have one1 := one1 i (beside t rfl)
  have one2 := one2 i (beside t rfl)
  cases ho : (os.get? i).join with
  | none => exact .inl ((one2.1 ho).trans (one1.1 ho).symm)
  | some w =>
    cases hy : (ys.get? i).join with
    | none =>
      rw [one1.2 hy] at ho
      cases ho
    | some v =>
      cases hz : (zs.get? i).join with
      | none =>
        rw [one2.2 hz] at ho
        cases ho
      | some u => exact .inr ⟨t, w, v, u, rfl, rfl, rfl, rfl, kids1 i w v ho hy, kids2 i w u ho hz⟩

namespace Overlays

variable {o y x z : Owned}

/-- Where the back edge's content is the store's, so is the overlay. -/
theorem settled (h : Overlays N R o x x z) : z = x := h.mix.settled h.ends h.laid h.takes h.roomy

/-- At an index each content is another's or the four stand so again. A listed
part may lie past the overlay's last only where the back edge's sequence is as
short. -/
theorem step (h : Overlays N R o y x z) (i : Nat) (short : R [] → ∀ t, ¬ N [(some t, i)]) :
    z.at? [i] = y.at? [i] ∨ z.at? [i] = x.at? [i] ∨ ∃ t w v u, y.at? [i] = some v ∧ z.at? [i] = some u ∧
      z.tag? = some t ∧ ¬ N [(some t, i)] ∧
      DiffersAt (placesBelow N [(some t, i)]) (placesBelow R [(some t, i)]) w v ∧
      DiffersAt (placesBelow N [(some t, i)]) (placesBelow R [(some t, i)]) w u ∧
      (x.at? [i] = none ∨ ∃ b, x.at? [i] = some b ∧
        Overlays (placesBelow N [(some t, i)]) (placesBelow R [(some t, i)]) w v b u) := by
  by_cases listed : ∃ t, z.tag? = some t ∧ N [(some t, i)]
  · obtain ⟨t', tag, n⟩ := listed
    have fixed : ¬ R [] := fun r => short r t' n
    rcases one_or_sequences h.out h.ends h.laid with rfl | ⟨hp, t, os, ys, zs, rfl, rfl, rfl⟩
    · exact .inl rfl
    cases tag
    rcases h.takes.at_one n with e | ⟨le, e⟩
    · exact .inr (.inl ((at_part hp _ zs i).trans e))
    · have len : ys.length = zs.length := (same_header h.out fixed h.ends h.laid).2
      exact .inl (by rw [at_part, at_part, e, past_end (len ▸ le)])
  · rcases one_or_sequences h.out h.ends h.laid with rfl | ⟨hp, t, os, ys, zs, rfl, rfl, rfl⟩
    · exact .inl rfl
    rcases parts_differ h.out (fun t tag n => listed ⟨t, tag, n⟩) h.ends h.laid with
      e | ⟨t, w, v, u, ho, hy, hz, tag, d1, d2⟩
    · exact .inl e
    cases tag
    have n : ¬ N [(some t, i)] := fun n => listed ⟨t, rfl, n⟩
    refine .inr (.inr ⟨t, w, v, u, hy, hz, rfl, n, d1, d2, ?_⟩)
    cases hx : x.at? [i] with
    | none => exact .inl rfl
    | some b =>
      refine .inr ⟨b, rfl, n, d1, d2, h.takes.child ((at_part hp _ zs i).symm.trans hz) hx,
        h.roomy.child ((at_part hp _ zs i).symm.trans hz) hx, ?_⟩
      have step := h.mix.step i
      rw [ho, hx, hz] at step
      rcases step with e | e | ⟨_, _, _, e1, e2, e3, m⟩
      · cases e
        exact .left _ _
      · cases e
        exact .right _ _
      · cases e1
        cases e2
        cases e3
        exact m

/-- Where the first two hold one value directly in them, the overlay holds it. -/
theorem same_one (h : Overlays N R o y x z) (fixed : ¬ R []) {p : Path} (len : p.length ≤ 1)
    (e : y.at? p = x.at? p) : z.at? p = y.at? p := by
  match p, len with
  | [], _ =>
    have e : y = x := by simpa [Owned.at?] using e
    subst e
    rw [h.settled]
  | [i], _ =>
    rcases h.step i fun r => absurd r fixed with h | h | ⟨t, w, v, u, hy, hz, _, _, _, _, h⟩
    · exact h
    · exact h.trans e.symm
    · rw [hy] at e ⊢
      rcases h with h | ⟨b, hb, h⟩
      · rw [h] at e
        cases e
      · rw [hb] at e
        cases e
        rw [hz, h.settled]

/-- The same of a word that only has to admit a position. -/
theorem same_admits (h : Overlays N R o y x z) (fixed : ¬ R []) {p : Path} (len : p.length ≤ 1) {k : Int}
    (e : lengthAdmits (y.at? p) k = lengthAdmits (x.at? p) k) :
    lengthAdmits (z.at? p) k = lengthAdmits (y.at? p) k := by
  have either : ∀ {N R : PlaceSet} {w v u : Owned}, ¬ N [] → DiffersAt N R w v → DiffersAt N R w u →
      lengthAdmits (some u) k = lengthAdmits (some v) k := by
    intro N R w v u out d1 d2
    rcases one_or_sequences out d1 d2 with rfl | ⟨_, _, _, _, _, _, rfl, rfl⟩ <;> rfl
  match p, len with
  | [], _ =>
    rw [show z.at? [] = some z by simp [Owned.at?], show y.at? [] = some y by simp [Owned.at?]]
    exact either h.out h.ends h.laid
  | [i], _ =>
    rcases h.step i fun r => absurd r fixed with h | h | ⟨t, w, v, u, hy, hz, _, n, d1, d2, _⟩
    · rw [h]
    · rw [h, e]
    · rw [hy, hz]
      exact either n d1 d2

end Overlays

/-! ## The listed places below a value -/

/-- `N` and `R` are the places of a list, from a value of a type that a path
leads to. -/
def Site (σ : StateSetting) (cs : List ChangedPlace) (pj : Bool) (ty : σ.Ty) (N R : PlaceSet) : Prop :=
  ∃ pj0 ty0 P s, TagSteps σ pj0 ty0 P s ty ∧ pj = (pj0 && s.isEmpty) ∧
    N = placesBelow (namedAt σ cs pj0 ty0) s ∧ R = placesBelow (roomsAt σ cs pj0 ty0) s

namespace Site

variable {cs : List ChangedPlace} {pj : Bool} {ty : σ.Ty}

theorem root (cs : List ChangedPlace) (pj : Bool) (ty : σ.Ty) :
    Site σ cs pj ty (namedAt σ cs pj ty) (roomsAt σ cs pj ty) :=
  ⟨pj, ty, [], [], .here _ _, by simp, rfl, rfl⟩

/-- A value a path leads to is no slot sequence. -/
theorem fixed (laws : StateLaws σ) (S : Site σ cs pj ty N R) : ¬ R [] := by
  obtain ⟨pj0, ty0, P, s, steps, _, _, rfl⟩ := S
  rintro ⟨c, _, room⟩
  rw [List.append_nil] at room
  exact room_no_value laws room steps

/-- A place that takes in a slot takes in the slot sequence. -/
theorem slots (laws : StateLaws σ) (ok : cs.any ChangedPlace.everyValue = false) (S : Site σ cs pj ty N R)
    (he : (σ.element ty).isSome = true) {b : Tagged} {e : Option Nat × Nat}
    (hb : b.map Prod.snd = slotsBelow σ pj ty) (n : N (b ++ [e])) : N b := by
  obtain ⟨pj0, ty0, P, s, steps, rfl, rfl, _⟩ := S
  obtain ⟨d, hd, s1, s2, eq, n⟩ := n
  rw [← List.append_assoc] at eq
  by_cases h0 : s2 = []
  · subst h0
    rw [List.append_nil] at eq
    rw [← eq] at n
    exact (slot_no_part laws (Bool.eq_false_iff.2 (List.any_eq_false.1 ok d hd)) steps he hb n).elim
  · rw [← List.dropLast_concat_getLast h0, ← List.append_assoc] at eq
    obtain ⟨eq, _⟩ := List.append_inj' eq rfl
    exact ⟨d, hd, s1, _, eq, n⟩

theorem below (S : Site σ cs pj ty N R) {Q : SPath} {r : Tagged} {el : σ.Ty} (steps : TagSteps σ pj ty Q r el)
    (ne : r ≠ []) : Site σ cs false el (placesBelow N r) (placesBelow R r) := by
  obtain ⟨pj0, ty0, P, s, first, rfl, rfl, rfl⟩ := S
  have join : ∀ M : PlaceSet, placesBelow (placesBelow M s) r = placesBelow M (s ++ r) :=
    fun M => funext fun q => congrArg M (List.append_assoc s r q).symm
  refine ⟨pj0, ty0, _, s ++ r, first.append steps, ?_, join _, join _⟩
  rw [List.isEmpty_eq_false_iff.2 (fun h => ne (List.append_eq_nil_iff.1 h).2), Bool.and_false]

end Site

/-! ## The overlay is observed as the store's content -/

/-- The four contents at a value a path of the type leads to, but for the entering
one. -/
def Followed (σ : StateSetting) (cs : List ChangedPlace) (pj : Bool) (ty : σ.Ty) (y x z : Owned) : Prop :=
  ∃ N R o, Site σ cs pj ty N R ∧ Overlays N R o y x z

theorem near_part (laws : StateLaws σ) {cs : List ChangedPlace} {el : σ.Ty} (S : Site σ cs false el N R) (out : ¬ N [])
    {w v u : Owned} {b : Option Owned} (d1 : DiffersAt N R w v) (d2 : DiffersAt N R w u)
    (h : b = none ∨ ∃ c, b = some c ∧ Overlays N R w v c u) :
    Near (Followed σ cs) el (some v) b (some u) := by
  rcases h with rfl | ⟨c, rfl, h⟩
  · exact .inr (.inr (.inl ⟨v, u, rfl, rfl, rfl, same_header out (S.fixed laws) d1 d2⟩))
  · exact .inr (.inr (.inr ⟨v, c, u, rfl, rfl, rfl, .inl ⟨N, R, w, S, h⟩⟩))

/-- A part directly in a value. -/
theorem near_step (laws : StateLaws σ) {cs : List ChangedPlace} {pj : Bool} {ty el : σ.Ty} {o y x z : Owned} {i : Nat}
    (S : Site σ cs pj ty N R) (h : Overlays N R o y x z)
    (steps : ∀ t, z.tag? = some t → ∃ Q, TagSteps σ pj ty Q [(some t, i)] el) :
    Near (Followed σ cs) el (y.at? [i]) (x.at? [i]) (z.at? [i]) := by
  rcases h.step i fun r => absurd r (S.fixed laws) with e | e | ⟨t, w, v, u, hy, hz, tag, n, d1, d2, more⟩
  · exact .inl e
  · exact .inr (.inl e)
  · obtain ⟨Q, steps⟩ := steps t tag
    rw [hy, hz]
    exact near_part laws (S.below steps (List.cons_ne_nil _ _)) n d1 d2 more

theorem overlays_blend (laws : StateLaws σ) {cs : List ChangedPlace} (ok : cs.any ChangedPlace.everyValue = false) :
    Blend σ (Followed σ cs) where
  head := fun ⟨_, _, _, S, h⟩ => same_header h.out (S.fixed laws) h.ends h.laid
  whole := fun ⟨_, _, _, _, h⟩ => h.settled
  elements := fun ⟨_, _, _, S, h⟩ _ e => h.same_one (S.fixed laws) (Nat.le_refl 1) e
  word := fun ⟨_, _, _, S, h⟩ mem e => h.same_one (S.fixed laws) ((laws.layout_flat _ _ _).1 _ mem) e
  admits := fun ⟨_, _, _, S, h⟩ mem e => h.same_admits (S.fixed laws) ((laws.layout_flat _ _ _).1 _ mem) e
  field := fun ⟨_, _, _, S, h⟩ hf => near_step laws S h fun _ _ => ⟨_, .field hf (.here _ _)⟩
  payload := fun ⟨_, _, _, S, h⟩ hv hf hn tag => near_step laws S h fun t ht => by
    cases tag.symm.trans ht
    exact ⟨_, .payload hv hf hn (.here _ _)⟩
  slot := by
    rintro pj ty y x z el k ⟨N, R, o, S, h⟩ he
    have some_ : (σ.element ty).isSome = true := by rw [he]; rfl
    have path : slotAt σ pj ty k = slotsBelow σ pj ty ++ [k] := by cases pj <;> rfl
    have len : (slotsBelow σ pj ty).length ≤ 1 := by
      cases pj with
      | true => exact Nat.zero_le 1
      | false => exact (laws.layout_flat ty o (.slot 0)).2
    rw [path]
    match hb : slotsBelow σ pj ty, len with
    | [], _ =>
      exact near_step laws S h fun t _ => ⟨[.index ""], .index (b := []) (e := (some t, k)) he hb.symm (.here _ _)⟩
    | [j], _ =>
      show Near _ _ (y.at? (j :: [k])) (x.at? (j :: [k])) (z.at? (j :: [k]))
      rw [at_cons y, at_cons x, at_cons z]
      rcases h.step j fun r => absurd r (S.fixed laws) with e | e | ⟨t, w, v, u, hy, hz, _, n, d1, d2, more⟩
      · exact .inl (by rw [e])
      · exact .inr (.inl (by rw [e]))
      have beside : ∀ t', ¬ placesBelow N [(some t, j)] [(some t', k)] := fun t' n' =>
        n (S.slots laws ok some_ (b := [(some t, j)]) (e := (some t', k)) hb.symm n')
      have site : ∀ t', Site σ cs false el (placesBelow (placesBelow N [(some t, j)]) [(some t', k)])
          (placesBelow (placesBelow R [(some t, j)]) [(some t', k)]) := fun t' =>
        S.below (.index (x := "") (b := [(some t, j)]) (e := (some t', k)) he hb.symm (.here _ _))
          (List.cons_ne_nil _ _)
      rw [hy, hz, Option.bind_some, Option.bind_some]
      rcases more with hx | ⟨b, hx, h⟩
      · rw [hx]
        rcases parts_differ n (fun t _ => beside t) d1 d2 with e | ⟨t', w', v', u', _, hv, hu, _, d1, d2⟩
        · exact .inl e
        · rw [hv, hu]
          exact near_part laws (site t') (beside t') d1 d2 (.inl rfl)
      · rw [hx, Option.bind_some]
        rcases h.step k fun _ => beside with e | e | ⟨t', w', v', u', hv, hu, _, _, d1, d2, more⟩
        · exact .inl e
        · exact .inr (.inl e)
        · rw [hv, hu]
          exact near_part laws (site t') (beside t') d1 d2 more

/-- The common comparison for both the observations at a header and the
paths outside a call's effects. If the list names the root, the overlay is
already the store. Otherwise the four contents can be followed below it. -/
theorem overlay_of_differs (laws : StateLaws σ) {cs : List ChangedPlace}
    (ok : cs.any ChangedPlace.everyValue = false) {pj : Bool} {ty : σ.Ty} {o y : Owned} (x : Owned)
    (ends : DiffersAt (namedAt σ cs pj ty) (roomsAt σ cs pj ty) o y) :
    headerOverlay σ pj o x ty cs = x ∨
      Overlays (namedAt σ cs pj ty) (roomsAt σ cs pj ty) o y x (headerOverlay σ pj o x ty cs) := by
  obtain ⟨takes, roomy⟩ := overlay_takes laws ok pj o x ty
  by_cases out : namedAt σ cs pj ty []
  · left
    simpa [Owned.at?] using takes [] out (.nil _) (.nil _)
  · exact .inr ⟨out, ends, overlay_differs pj o x ty cs, takes, roomy, headerOverlay_mix pj o x ty cs⟩

/-- Where the content `y` differs from `o` only at the listed places and is
observed as `x`, so is the overlay of `o` that takes those places from `x`. -/
theorem overlay_observed (laws : StateLaws σ) {cs : List ChangedPlace} (ok : cs.any ChangedPlace.everyValue = false)
    {pj : Bool} {ty : σ.Ty} {o y : Owned} (x : Owned)
    (ends : DiffersAt (namedAt σ cs pj ty) (roomsAt σ cs pj ty) o y) (idx : String → Option Int)
    {region : ObservationPath} (divides : Divides region) (base : Path)
    (count : pj = true → (σ.element ty).isSome = true ∧ y.partCount = x.partCount)
    (same : observePath σ idx region base ty (some y) pj = observePath σ idx region base ty (some x) pj) :
    observePath σ idx region base ty (some (headerOverlay σ pj o x ty cs)) pj =
      observePath σ idx region base ty (some x) pj := by
  rcases overlay_of_differs laws ok x ends with whole | parts
  · rw [whole]
  · exact (observe_blend idx laws (overlays_blend laws ok) region divides pj base ty y x _ count
      ⟨_, _, o, .root cs pj ty, parts⟩ same).trans same

/-- A content that differs from `o` only at the listed places is the overlay of `o`
that takes them from it. -/
theorem overlay_whole (laws : StateLaws σ) {cs : List ChangedPlace} (ok : cs.any ChangedPlace.everyValue = false)
    {pj : Bool} {ty : σ.Ty} {o x : Owned} (ends : DiffersAt (namedAt σ cs pj ty) (roomsAt σ cs pj ty) o x) :
    headerOverlay σ pj o x ty cs = x := by
  exact (overlay_of_differs laws ok x ends).elim id Overlays.settled

end HeaderPlaces
end StateProof
end Kernel
