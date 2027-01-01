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

/-- Along a path the incoming version and the store need only agree on
the defaults of sparse parents. At a named ancestor the overlay has
already copied the entire table. -/
theorem matched_of_compatible {o y x z : Owned} (closed : ∀ r s, N r → N (r ++ s))
    (ends : DiffersAt N R o y) (laid : DiffersAt N R o z) (takes : MatchedTakes N z x)
    {p : Path} (reach : ReachesWithKeys z p) (above : HasAbove x p)
    (parents : CompatibleKeys y x p) : Matched z x p := by
  rcases matched_or (w := z) (h := x) p with r | ⟨q, i, pre, prior, stop⟩
  · exact r
  exfalso
  refine stop ⟨reach q i pre, ?_⟩
  intro s hs
  by_cases n : N (tagsTo (some o) q)
  · have named : N (tagsTo (some z) q) := by
      rcases laid.listed_or_tags closed q with both | same
      · exact both.2
      · rwa [← same]
    have eq := takes q named prior (above.above ((List.prefix_append q [i]).trans pre))
    exact ⟨s, eq.symm.trans hs, rfl⟩
  have out : ¬ placesBelow N (tagsTo (some o) q) [] := by simpa [placesBelow] using n
  rcases laid.at_ closed q with here | ⟨_, empty⟩ | ⟨u, v, hu, hv, d⟩
  · exact absurd here out
  · rw [hs] at empty
    cases empty
  rw [hs] at hv
  cases hv
  obtain ⟨a, rfl, layout, _⟩ := d.to_keyed.resolve_left out
  rcases ends.at_ closed q with here | ⟨empty, _⟩ | ⟨u, v, hu', hv', diff⟩
  · exact absurd here out
  · rw [hu] at empty
    cases empty
  rw [hu] at hu'
  cases hu'
  cases diff with
  | named here => exact absurd here out
  | same =>
    obtain ⟨t, ht, eq⟩ := parents q i pre a hv'
    exact ⟨t, ht, layout.symm.trans eq⟩
  | keyed same _ _ =>
    obtain ⟨t, ht, eq⟩ := parents q i pre _ hv'
    exact ⟨t, ht, layout.symm.trans (same.trans eq)⟩

/-- The store itself is the incoming version for a whole value. -/
theorem matched_of_differs {o x z : Owned} (closed : ∀ r s, N r → N (r ++ s))
    (ends : DiffersAt N R o x) (laid : DiffersAt N R o z) (takes : MatchedTakes N z x)
    {p : Path} (reach : ReachesWithKeys z p) (above : HasAbove x p) : Matched z x p :=
  matched_of_compatible closed ends laid takes reach above fun _ _ _ s hs => ⟨s, hs, rfl⟩

theorem overlay_at_end (laws : StateLaws σ) {cs : List ChangedPlace} (ok : cs.any ChangedPlace.everyValue = false)
    {pj : Bool} {ty : σ.Ty} {o x : Owned} (ends : DiffersAt (namedAt σ cs pj ty) (roomsAt σ cs pj ty) o x) :
    TakesAt (namedAt σ cs pj ty) (headerOverlay σ pj o x ty cs) x ∧
      Roomy (roomsAt σ cs pj ty) (headerOverlay σ pj o x ty cs) x := by
  obtain ⟨takes, room⟩ := overlay_matched laws ok pj o x ty
  have laid := overlay_differs (σ := σ) pj o x ty cs
  constructor
  · intro p name reach above
    exact takes p name (matched_of_differs (named_closed _ _ _) ends laid takes reach above) above
  · intro p hp hp' t ps qs name reach hz hx
    exact room p hp hp' t ps qs name
      (matched_of_differs (named_closed _ _ _) ends laid takes reach (.of_value hx)) hz hx

/-- A content that differs from `o` only at the listed places is the overlay of `o`
that takes them from it. -/
theorem overlay_whole (laws : StateLaws σ) {cs : List ChangedPlace} (ok : cs.any ChangedPlace.everyValue = false)
    {pj : Bool} {ty : σ.Ty} {o x : Owned} (ends : DiffersAt (namedAt σ cs pj ty) (roomsAt σ cs pj ty) o x) :
    headerOverlay σ pj o x ty cs = x := by
  obtain ⟨takes, room⟩ := overlay_at_end laws ok ends
  exact (headerOverlay_mix (σ := σ) pj o x ty cs).settled ends (overlay_differs pj o x ty cs) takes room

/-! ## Four contents at one part -/

/-- `y` and `z` are `o` but at the listed places, where `z` holds what `x` does. -/
structure Overlays (N R : PlaceSet) (o y x z : Owned) : Prop where
  out : ¬ N []
  ends : DiffersAt N R o y
  laid : DiffersAt N R o z
  takes : ∀ p, CompatibleKeys y x p → N (tagsTo (some z) p) → ReachesWithKeys z p →
    HasAbove x p → z.at? p = x.at? p
  roomy : ∀ p, CompatibleKeys y x p → ∀ hp hp' t ps qs, R (tagsTo (some z) p) →
    ReachesWithKeys z p → z.at? p = some (.agg hp t ps) → x.at? p = some (.agg hp' t qs) →
    qs.length ≤ ps.length
  mix : Mix o x z

/-- Non-aggregate nodes can also be keyed tables with the same default. -/
theorem one_or_sequences {o y z : Owned} (out : ¬ N []) (first : DiffersAt N R o y) (second : DiffersAt N R o z) :
    y = z ∨ (∃ hp t os ys zs, o = .agg hp t os ∧ y = .agg hp t ys ∧ z = .agg hp t zs) ∨
      ∃ os ys zs, o = .keyed os ∧ y = .keyed ys ∧ z = .keyed zs := by
  by_cases seq : ∃ hp t os, o = .agg hp t os
  · obtain ⟨hp, t, os, rfl⟩ := seq
    obtain ⟨ys, rfl, _⟩ := first.from_agg.resolve_left out
    obtain ⟨zs, rfl, _⟩ := second.from_agg.resolve_left out
    exact .inr (.inl ⟨hp, t, os, ys, zs, rfl, rfl, rfl⟩)
  by_cases table : ∃ os, o = .keyed os
  · obtain ⟨os, rfl⟩ := table
    have key : ∀ {v}, DiffersAt N R (.keyed os) v → ∃ s, v = .keyed s := by
      intro v d
      cases d with
      | named n => exact (out n).elim
      | same | keyed => exact ⟨_, rfl⟩
    obtain ⟨ys, rfl⟩ := key first
    obtain ⟨zs, rfl⟩ := key second
    exact .inr (.inr ⟨os, ys, zs, rfl, rfl, rfl⟩)
  have plain : ∀ hp t os, o ≠ .agg hp t os := fun hp t os e => seq ⟨hp, t, os, e⟩
  have no : ∀ s, o ≠ .keyed s := fun s e => table ⟨s, e⟩
  exact .inl (((first.plain plain no).resolve_left out).symm.trans ((second.plain plain no).resolve_left out))

/-- Away from a slot sequence that may have grown they have as many parts. -/
theorem same_header {o y z : Owned} (out : ¬ N []) (fixed : ¬ R []) (first : DiffersAt N R o y)
    (second : DiffersAt N R o z) : SameHeader y z := by
  rcases one_or_sequences out first second with rfl | ⟨hp, t, os, ys, zs, rfl, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl, rfl⟩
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
  · exact ⟨rfl, rfl⟩

private theorem child_diff {o v : Owned} {i : Nat} (d : DiffersAt N R o v) (out : ¬ N [])
    (beside : ¬ N [(o.tag?, i)]) :
    (o.at? [i] = none ↔ v.at? [i] = none) ∧
      ∀ w a, o.at? [i] = some w → v.at? [i] = some a →
        DiffersAt (placesBelow N [(o.tag?, i)]) (placesBelow R [(o.tag?, i)]) w a := by
  cases d with
  | named n => exact (out n).elim
  | same =>
    refine ⟨Iff.rfl, fun w a hw ha => ?_⟩
    cases Option.some.inj (hw.symm.trans ha)
    exact .same _
  | parts _ one kids =>
    rw [at_part, at_part]
    exact ⟨one i beside, kids i⟩
  | keyed _ one kids =>
    rw [at_keyed, at_keyed]
    exact ⟨one i beside, kids i⟩

theorem parts_differ {o y z : Owned} {i : Nat} (out : ¬ N []) (beside : ∀ t, z.tag? = t → ¬ N [(t, i)])
    (first : DiffersAt N R o y) (second : DiffersAt N R o z) :
    z.at? [i] = y.at? [i] ∨ ∃ t w v u, o.at? [i] = some w ∧ y.at? [i] = some v ∧ z.at? [i] = some u ∧
      z.tag? = t ∧ DiffersAt (placesBelow N [(t, i)]) (placesBelow R [(t, i)]) w v ∧
      DiffersAt (placesBelow N [(t, i)]) (placesBelow R [(t, i)]) w u := by
  have tag : z.tag? = o.tag? := by
    cases second with
    | named n => exact (out n).elim
    | same | parts | keyed => rfl
  obtain ⟨one1, kids1⟩ := child_diff first out (beside _ tag)
  obtain ⟨one2, kids2⟩ := child_diff second out (beside _ tag)
  cases ho : o.at? [i] with
  | none => exact .inl ((one2.1 ho).trans (one1.1 ho).symm)
  | some w =>
    obtain ⟨v, hy⟩ := Option.ne_none_iff_exists'.1 (mt one1.2 (by rw [ho]; simp))
    obtain ⟨u, hz⟩ := Option.ne_none_iff_exists'.1 (mt one2.2 (by rw [ho]; simp))
    exact .inr ⟨_, w, v, u, rfl, hy, hz, tag, kids1 w v ho hy, kids2 w u ho hz⟩

theorem CompatibleKeys.under {y x v b : Owned} {p : Path} {i : Nat}
    (below : CompatibleKeys v b p) (plain : ∀ m, y ≠ .keyed m)
    (hy : y.at? [i] = some v) (hx : x.at? [i] = some b) : CompatibleKeys y x (i :: p) := by
  intro q j pre m hm
  cases q with
  | nil => exact absurd (by simpa [Owned.at?] using hm) (plain m)
  | cons k q =>
    obtain ⟨rfl, tailPre⟩ := List.cons_prefix_cons.1 pre
    rw [at_cons, hy, Option.bind_some] at hm
    rw [at_cons, hx, Option.bind_some]
    exact below q j tailPre m hm

theorem plain_of_unmapped {y : Owned} {i : Nat} {p : Path} (clear : y.unmapped (i :: p) = true) :
    ∀ m, y ≠ .keyed m := by
  intro m eq
  exact unmapped_iff.1 clear [] (i :: p) rfl (List.cons_ne_nil _ _) m (by simp [Owned.at?, eq])

namespace Overlays

variable {o y x z : Owned}

/-- Where the back edge's content is the store's, so is the overlay. -/
theorem settled (h : Overlays N R o x x z) : z = x := by
  have same : ∀ p, CompatibleKeys x x p := fun _ _ _ _ m hm => ⟨m, hm, rfl⟩
  exact h.mix.settled h.ends h.laid (fun p => h.takes p (same p)) (fun p => h.roomy p (same p))

/-- At an index each content is another's or the four stand so again. A listed
part may lie past the overlay's last only where the back edge's sequence is as
short. -/
theorem step (h : Overlays N R o y x z) (i : Nat) (plain : ∀ m, y ≠ .keyed m)
    (short : R [] → ∀ t, ¬ N [(t, i)]) :
    z.at? [i] = y.at? [i] ∨ z.at? [i] = x.at? [i] ∨ ∃ t w v u, y.at? [i] = some v ∧ z.at? [i] = some u ∧
      z.tag? = t ∧ ¬ N [(t, i)] ∧
      DiffersAt (placesBelow N [(t, i)]) (placesBelow R [(t, i)]) w v ∧
      DiffersAt (placesBelow N [(t, i)]) (placesBelow R [(t, i)]) w u ∧
      (x.at? [i] = none ∨ ∃ b, x.at? [i] = some b ∧
        Overlays (placesBelow N [(t, i)]) (placesBelow R [(t, i)]) w v b u) := by
  by_cases listed : ∃ t, z.tag? = t ∧ N [(t, i)]
  · obtain ⟨t', tag, n⟩ := listed
    have fixed : ¬ R [] := fun r => short r t' n
    rcases one_or_sequences h.out h.ends h.laid with rfl | ⟨hp, t, os, ys, zs, rfl, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl, rfl⟩
    · exact .inl rfl
    · subst t'
      by_cases lt : i < zs.length
      · have compatible : CompatibleKeys (.agg hp t ys) x [i] := by
          intro q j pre m hm
          cases q with
          | nil => simp [Owned.at?] at hm
          | cons k q => simp [List.cons_prefix_cons] at pre
        exact .inr (.inl (h.takes [i] compatible (by rw [tagsTo_agg]; exact n) (.one lt) (.one x i)))
      · have len : ys.length = zs.length := (same_header h.out fixed h.ends h.laid).2
        have le := Nat.le_of_not_lt lt
        exact .inl (by rw [at_part, at_part, past_end le, past_end (len ▸ le)])
    · exact absurd rfl (plain _)
  · rcases parts_differ h.out (fun t tag n => listed ⟨t, tag, n⟩) h.ends h.laid with
      e | ⟨t, w, v, u, ho, hy, hz, tag, d1, d2⟩
    · exact .inl e
    have n : ¬ N [(t, i)] := fun nt => listed ⟨t, tag, nt⟩
    refine .inr (.inr ⟨t, w, v, u, hy, hz, tag, n, d1, d2, ?_⟩)
    cases hx : x.at? [i] with
    | none => exact .inl rfl
    | some b =>
      have reach := setAt_reaches (Owned.setAt_of_at? [] z i u hz)
      have names : ∀ p, tagsTo (some z) (i :: p) = [(t, i)] ++ tagsTo (some u) p := by
        intro p
        rw [tagsTo_cons, Option.bind_some, Option.bind_some, tag, hz]
        rfl
      refine .inr ⟨b, rfl, n, d1, d2, ?_, ?_, ?_⟩
      · intro p compatible name r a
        have eq := h.takes (i :: p) (compatible.under plain hy hx) (by rw [names]; exact name) (r.step reach hz) (a.cons hx)
        rw [at_cons, hz, at_cons, hx] at eq
        exact eq
      · intro p compatible k l g ps qs name r ha hb
        refine h.roomy (i :: p) (compatible.under plain hy hx) k l g ps qs (by rw [names]; exact name) (r.step reach hz) ?_ ?_
        · rw [at_cons, hz]; exact ha
        · rw [at_cons, hx]; exact hb
      · have step := h.mix.step i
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
    (clear : y.unmapped p = true)
    (e : y.at? p = x.at? p) : z.at? p = y.at? p := by
  match p, len with
  | [], _ =>
    have e : y = x := by simpa [Owned.at?] using e
    subst e
    rw [h.settled]
  | [i], _ =>
    rcases h.step i (plain_of_unmapped clear) fun r => absurd r fixed with h | h | ⟨t, w, v, u, hy, hz, _, _, _, _, h⟩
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
theorem same_admits (h : Overlays N R o y x z) (fixed : ¬ R []) {p : Path} (len : p.length ≤ 1)
    (clear : y.unmapped p = true) {k : Int}
    (e : lengthAdmits (y.at? p) k = lengthAdmits (x.at? p) k) :
    lengthAdmits (z.at? p) k = lengthAdmits (y.at? p) k := by
  have either : ∀ {N R : PlaceSet} {w v u : Owned}, ¬ N [] → DiffersAt N R w v → DiffersAt N R w u →
      lengthAdmits (some u) k = lengthAdmits (some v) k := by
    intro N R w v u out d1 d2
    rcases one_or_sequences out d1 d2 with rfl | ⟨_, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, rfl, rfl⟩ <;> rfl
  match p, len with
  | [], _ =>
    rw [show z.at? [] = some z by simp [Owned.at?], show y.at? [] = some y by simp [Owned.at?]]
    exact either h.out h.ends h.laid
  | [i], _ =>
    rcases h.step i (plain_of_unmapped clear) fun r => absurd r fixed with h | h | ⟨t, w, v, u, hy, hz, _, n, d1, d2, _⟩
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
    exact (slot_no_part laws (Bool.eq_false_iff.2 (List.any_eq_false.1 ok d hd)) steps (StateSetting.wild_some he) hb n).elim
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
    Near true (Followed σ cs) el (some v) b (some u) := by
  rcases h with rfl | ⟨c, rfl, h⟩
  · exact .inr (.inr (.inl ⟨v, u, rfl, rfl, rfl, same_header out (S.fixed laws) d1 d2⟩))
  · exact .inr (.inr (.inr ⟨v, c, u, rfl, rfl, rfl, .inl ⟨N, R, w, S, h⟩⟩))

/-- A part directly in a value. -/
theorem near_step (laws : StateLaws σ) {cs : List ChangedPlace} {pj : Bool} {ty el : σ.Ty} {o y x z : Owned} {i : Nat}
    (S : Site σ cs pj ty N R) (h : Overlays N R o y x z)
    (clear : y.unmapped [i] = true) (steps : ∀ t, z.tag? = t → ∃ Q, TagSteps σ pj ty Q [(t, i)] el) :
    Near true (Followed σ cs) el (y.at? [i]) (x.at? [i]) (z.at? [i]) := by
  rcases h.step i (plain_of_unmapped clear) fun r => absurd r (S.fixed laws) with e | e | ⟨t, w, v, u, hy, hz, tag, n, d1, d2, more⟩
  · exact .inl e
  · exact .inr (.inl e)
  · obtain ⟨Q, steps⟩ := steps t tag
    rw [hy, hz]
    exact near_part laws (S.below steps (List.cons_ne_nil _ _)) n d1 d2 more

theorem overlays_blend (laws : StateLaws σ) {cs : List ChangedPlace} (ok : cs.any ChangedPlace.everyValue = false) :
    Blend σ true (Followed σ cs) where
  head := fun ⟨_, _, _, S, h⟩ => same_header h.out (S.fixed laws) h.ends h.laid
  whole := fun ⟨_, _, _, _, h⟩ => h.settled
  elements := fun ⟨_, _, _, S, h⟩ _ clear e => h.same_one (S.fixed laws) (Nat.le_refl 1) (clear rfl) e
  word := fun ⟨_, _, _, S, h⟩ mem clear e => h.same_one (S.fixed laws) ((laws.layout_flat _ _ _).1 _ mem) (clear rfl) e
  admits := fun ⟨_, _, _, S, h⟩ mem clear e => h.same_admits (S.fixed laws) ((laws.layout_flat _ _ _).1 _ mem) (clear rfl) e
  field := fun ⟨_, _, _, S, h⟩ hf clear => near_step laws S h (clear rfl) fun _ _ => ⟨_, .field hf (.here _ _)⟩
  payload := fun ⟨_, _, _, S, h⟩ hv hf hn tag clear => near_step laws S h (clear rfl) fun t ht => by
    obtain rfl := tag.symm.trans ht
    exact ⟨_, .payload hv hf hn (.here _ _)⟩
  slot := by
    rintro pj ty y x z el k ⟨N, R, o, S, h⟩ he safe
    have clear := safe rfl
    have some_ : (σ.element ty).isSome = true := by rw [he]; rfl
    have path : slotAt σ pj ty k = slotsBelow σ pj ty ++ [k] := by cases pj <;> rfl
    have len : (slotsBelow σ pj ty).length ≤ 1 := by
      cases pj with
      | true => exact Nat.zero_le 1
      | false => exact (laws.layout_flat ty o (.slot 0)).2
    rw [path] at clear ⊢
    match hb : slotsBelow σ pj ty, len with
    | [], _ =>
      rw [hb] at clear
      exact near_step laws S h clear fun t _ => ⟨[.index ""], .index (b := []) (e := (t, k)) (StateSetting.wild_of_element he) hb.symm (.here _ _)⟩
    | [j], _ =>
      show Near true _ _ (y.at? (j :: [k])) (x.at? (j :: [k])) (z.at? (j :: [k]))
      rw [at_cons y, at_cons x, at_cons z]
      rw [hb] at clear
      rcases h.step j (plain_of_unmapped (i := j) (p := [k]) clear) fun r => absurd r (S.fixed laws) with e | e | ⟨t, w, v, u, hy, hz, _, n, d1, d2, more⟩
      · exact .inl (by rw [e])
      · exact .inr (.inl (by rw [e]))
      have beside : ∀ t', ¬ placesBelow N [(t, j)] [(t', k)] := fun t' n' =>
        n (S.slots laws ok some_ (b := [(t, j)]) (e := (t', k)) hb.symm n')
      have site : ∀ t', Site σ cs false el (placesBelow (placesBelow N [(t, j)]) [(t', k)])
          (placesBelow (placesBelow R [(t, j)]) [(t', k)]) := fun t' =>
        S.below (.index (x := "") (b := [(t, j)]) (e := (t', k)) (StateSetting.wild_of_element he) hb.symm (.here _ _))
          (List.cons_ne_nil _ _)
      rw [hy, hz, Option.bind_some, Option.bind_some]
      rcases more with hx | ⟨b, hx, h⟩
      · rw [hx]
        rcases parts_differ n (fun t _ => beside t) d1 d2 with e | ⟨t', w', v', u', _, hv, hu, _, d1, d2⟩
        · exact .inl e
        · rw [hv, hu]
          exact near_part laws (site t') (beside t') d1 d2 (.inl rfl)
      · rw [hx, Option.bind_some]
        have plain : ∀ m, v ≠ .keyed m := by
          intro m eq
          exact unmapped_iff.1 clear [j] [k] rfl (List.cons_ne_nil _ _) m (by rw [hy, eq])
        rcases h.step k plain fun _ => beside with e | e | ⟨t', w', v', u', hv, hu, _, _, d1, d2, more⟩
        · exact .inl e
        · exact .inr (.inl e)
        · rw [hv, hu]
          exact near_part laws (site t') (beside t') d1 d2 more

end HeaderPlaces
end StateProof
end Kernel
