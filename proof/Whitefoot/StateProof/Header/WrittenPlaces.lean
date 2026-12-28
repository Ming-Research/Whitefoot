import Whitefoot.StateProof.Header.ReturnedPlaces

/-!
# Places kept by one write [REF-1, STATE-3]

A write changes one part of a version. Every shape above another place is
kept, so a location that named the place names it still. Where the written
part is the place itself, the location names it if the write leaves a value.
A write above the place ends the reference, and is left out by `beside`.
-/

namespace Kernel.StateProof

open HeaderPlaces NamedPlaces CallWrites

variable {o y : Owned} {x : Option Owned} {q r : Path}

/-- A part that is set lies above no proper prefix of a path that does not
pass through it. -/
theorem put_shapes (set : o.setAt q x = some y) (off : q <+: r → q = r) : ShapesAbove o y r := by
  intro s i t eq
  have beyond : ¬ q <+: s := by
    intro pre
    have same := off (pre.trans ⟨i :: t, eq.symm⟩)
    have short := pre.length_le
    rw [same, eq, List.length_append, List.length_cons] at short
    omega
  by_cases above : s <+: q
  · exact setAt_shape_above set above fun e => beyond (e ▸ List.prefix_refl _)
  · cases q with
    | nil => exact absurd (List.nil_prefix) beyond
    | cons k rest =>
      rw [shapeAt_some, shapeAt_some, (setAt_reads rest k o y x set).2 s beyond above]

theorem put_present (set : o.setAt q x = some y) (off : q <+: r → q = r ∧ x.isSome = true)
    (value : (o.at? r).isSome = true) : (y.at? r).isSome = true := by
  by_cases over : q <+: r
  · obtain ⟨rfl, some_⟩ := off over
    cases q with
    | nil =>
      rw [setAt_nil] at set
      cases set
    | cons k rest =>
      rw [(setAt_reads rest k o y x set).1]
      exact some_
  · by_cases above : r <+: q
    · have same := setAt_shape_above set above fun e => over (e ▸ List.prefix_refl _)
      rw [shapeAt_some, shapeAt_some] at same
      have both := congrArg Option.isSome same
      rw [Option.isSome_map, Option.isSome_map] at both
      rw [both]
      exact value
    · cases q with
      | nil => exact absurd (List.nil_prefix) over
      | cons k rest =>
        rw [(setAt_reads rest k o y x set).2 r over above]
        exact value

namespace SavedInput

variable {σ : StateSetting} {projection : Option String} {base : Option Place} {parent : Option Held}
  {p z : Place}

theorem lands_unique (h : LandsFrom projection base parent p q) (h' : LandsFrom projection base parent z q) :
    p = z := by
  cases projection with
  | none =>
    obtain ⟨b, hb, rfl⟩ := h
    obtain ⟨c, hc, rfl⟩ := h'
    obtain rfl := Option.some.inj (hb.symm.trans hc)
    rfl
  | some _ =>
    obtain ⟨b, es, ks, i, e, tail_, hp, he, rfl, rfl⟩ := h
    obtain ⟨b', es', ks', i', e', tail', hp', he', eq, rfl⟩ := h'
    obtain ⟨rfl, rfl, rfl⟩ := Held.range.inj (Option.some.inj (hp.symm.trans hp'))
    obtain ⟨rfl, rfl⟩ := List.cons.inj eq
    obtain rfl := Option.some.inj (he.symm.trans he')
    rfl

/-- A path below another leads to a place below the other's. -/
theorem lands_below {s : Path} (h : LandsFrom projection base parent p q)
    (h' : LandsFrom projection base parent z (q ++ s)) : p.covers z = true ∧ (p = z → s = []) := by
  have same := lands_unique (h.append s) h'
  subst same
  refine ⟨covers_append p s, fun eq => ?_⟩
  have len := congrArg (fun a : Place => a.path.length) eq
  simp only [List.length_append] at len
  exact List.eq_nil_of_length_eq_zero (by omega)

theorem landsFrom_of {S : State σ} {memo : List (String × Option Held)} {p0 : Place} {root : String}
    (h : Writes.Lands S memo p0 root p q) :
    LandsFrom (S.projectionOf root) (some p0) ((S.projectionOf root).bind (contentIn memo)) p q := by
  unfold Writes.Lands at h
  cases proj : S.projectionOf root with
  | none =>
    rw [proj] at h
    exact ⟨p0, rfl, h⟩
  | some c =>
    rw [proj] at h
    exact h

variable {locs : List HeaderLoc} {root : String} {ty refTy : Option σ.Ty} {g : Held} {cs : List (Option Owned)}

/-- The version after a write is one more content with the same witnesses. -/
theorem NamesHeld.put {old new h : Option Held}
    (n : NamesHeld σ locs root projection base parent ty refTy g cs) (before : ownedOf old ∈ cs)
    (lands : LandsFrom projection base parent p q) (wrote : Writes.Written q h old new)
    (beside : ∀ z ∈ heldPlaces g, p.covers z = true → p = z ∧ (ownedOf h).isSome = true) :
    NamesHeld σ locs root projection base parent ty refTy g (ownedOf new :: cs) := by
  intro z hz
  obtain ⟨d, hd, hr, mode, r, T, u, el, path, hty, type, all⟩ := n z hz
  refine ⟨d, hd, hr, mode, r, T, u, el, path, hty, type, fun c hc => ?_⟩
  rcases List.mem_cons.1 hc with rfl | mem
  · have way : LandsFrom projection base parent z r := versionPath_lands path
    have off : q <+: r → q = r ∧ (ownedOf h).isSome = true := by
      rintro ⟨s, eq⟩
      rw [← eq] at way
      obtain ⟨over, whole⟩ := lands_below lands way
      obtain ⟨same, some_⟩ := beside z hz over
      rw [whole same, List.append_nil] at eq
      exact ⟨eq, some_⟩
    obtain ⟨w, value, named⟩ := all _ before
    rcases wrote with ⟨nil, whole⟩ | ⟨a, b, _, rfl, rfl, set⟩
    · subst q
      obtain ⟨here, some_⟩ := off List.nil_prefix
      subst r
      obtain ⟨b, eq⟩ := Option.isSome_iff_exists.1 some_
      refine ⟨b, (congrArg ownedOf whole).trans eq, named.of_above ?_ fun _ => ?_⟩
      · intro r i s none_
        exact absurd none_.symm (by simp)
      · rw [show b.at? [] = some b by simp [Owned.at?]]
        rfl
    · cases value
      exact ⟨b, rfl, named.of_above (put_shapes set fun over => (off over).1) (put_present set off)⟩
  · exact all c mem

end SavedInput
end Kernel.StateProof
