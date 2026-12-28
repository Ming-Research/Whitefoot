import Whitefoot.DescribeProof.HeldReferences.Header

/-!
# Comparing a header path with the prefix it describes

The summary records its own subscripts. Even without comparing their
values with the input's, two successful paths of the same shape that
cover one place end at the same location [STATE-5].
-/

namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.SavedPaths

variable {σ : StateSetting} {i j : String → Option Int}

/-- A subscript tests the physical slot but does not change how much of
its path is consumed. Once both tests succeed the remainder is unique. -/
theorem after_same_shape {P Q : SPath} (shape : SamePath (fun _ => none) (fun _ => none) P Q)
    {ty : σ.Ty} {q : Path} {x y : σ.Ty × Path}
    (left : afterPath σ i ty P q = some x) (right : afterPath σ j ty Q q = some y) : x = y := by
  induction shape generalizing ty q with
  | nil => exact Option.some.inj (left.symm.trans right)
  | field f _ ih =>
    cases h : σ.field ty f with
    | none => simp [afterPath, h] at left
    | some pair =>
      obtain ⟨n, el⟩ := pair
      cases q with
      | nil => simp [afterPath, h] at left
      | cons k rest =>
        by_cases eq : n = k
        · simp only [afterPath, h, eq, ↓reduceIte] at left right
          exact ih left right
        · simp [afterPath, h, eq] at left
  | payload vn f _ ih =>
    cases h : σ.payloadField ty vn f with
    | none => simp [afterPath, h] at left
    | some pair =>
      obtain ⟨n, el⟩ := pair
      cases q with
      | nil => simp [afterPath, h] at left
      | cons k rest =>
        by_cases eq : n = k
        · simp only [afterPath, h, eq, ↓reduceIte] at left right
          exact ih left right
        · simp [afterPath, h, eq] at left
  | index _ _ ih =>
    cases he : σ.element ty with
    | none => simp [afterPath, he] at left
    | some el =>
      cases hk : slotUnder σ ty q with
      | none => simp [afterPath, he, hk] at left
      | some k =>
        simp only [afterPath, he, hk] at left right
        split at left
        · split at right
          · exact ih left right
          · cases right
        · cases left

theorem below_after (laws : StateLaws σ) {S : Store} {a b : Place} {ty : σ.Ty} {P : SPath}
    (selected : placeBelow σ S i a ty P = some b) :
    ∃ d t, b = ⟨a.root, a.path ++ d⟩ ∧ ∀ r, afterPath σ i ty P (d ++ r) = some (t, r) := by
  cases P with
  | nil =>
    have eq : a = b := Option.some.inj selected
    exact ⟨[], ty, by rw [← eq, List.append_nil], fun _ => rfl⟩
  | cons step rest =>
    unfold placeBelow at selected
    rw [show (step :: rest).isEmpty = false from rfl, ite_eq_right Bool.false_ne_true] at selected
    obtain ⟨w, _, h⟩ := Option.bind_eq_some_iff.1 selected
    obtain ⟨⟨d, t⟩, walk, eq⟩ := Option.map_eq_some_iff.1 h
    exact ⟨d, t, eq.symm, (afterPath_walk laws _ _ _ _ _ walk).2⟩

theorem below_same_shape (laws : StateLaws σ) {S : Store} {a b c q : Place} {ty : σ.Ty} {P Q : SPath}
    (shape : SamePath (fun _ => none) (fun _ => none) P Q)
    (left : placeBelow σ S i a ty P = some b) (right : placeBelow σ S j a ty Q = some c)
    (hb : b.covers q = true) (hc : c.covers q = true) : b = c := by
  obtain ⟨d, t, rfl, one⟩ := below_after laws left
  obtain ⟨e, u, rfl, two⟩ := below_after laws right
  obtain ⟨r, hr⟩ := covers_split hb
  obtain ⟨s, hs⟩ := covers_split hc
  have paths : (a.path ++ d) ++ r = (a.path ++ e) ++ s := congrArg Place.path (hr.symm.trans hs)
  rw [List.append_assoc, List.append_assoc] at paths
  have same := List.append_cancel_left paths
  have rest := one r
  rw [same] at rest
  have eq : r = s := congrArg Prod.snd (after_same_shape shape rest (two s))
  subst s
  rw [List.append_cancel_right same]

theorem selected_same_shape (laws : StateLaws σ) {S : Store} {g : Held} {b c q : Place} {ty : σ.Ty} {P Q : SPath}
    (apart : ∀ base es ks, g = .range base es ks → placesApart es = true)
    (shape : SamePath (fun _ => none) (fun _ => none) P Q)
    (left : selectedPlace σ S i ty g P = some b) (right : selectedPlace σ S j ty g Q = some c)
    (hb : b.covers q = true) (hc : c.covers q = true) : b = c := by
  cases g with
  | owned _ => simp [selectedPlace] at left
  | ref p ks =>
    rw [selected_one] at left right
    exact below_same_shape laws shape left right hb hc
  | range base es ks =>
    cases shape with
    | nil => simp [selectedPlace] at left
    | field .. => simp [selectedPlace] at left
    | payload .. => simp [selectedPlace] at left
    | index _ tail =>
      obtain ⟨x, t, e, _, _, ht, he, first⟩ := selected_element _ _ _ _ _ _ _ _ left
      obtain ⟨y, u, f, _, _, hu, hf, second⟩ := selected_element _ _ _ _ _ _ _ _ right
      have slot := placesApart_index (apart base es ks rfl) he hf
        (covers_through (below_covers first) hb) (covers_through (below_covers second) hc)
      rw [slot] at he
      obtain rfl := Option.some.inj (ht.symm.trans hu)
      obtain rfl := Option.some.inj (he.symm.trans hf)
      exact below_same_shape laws tail first second hb hc

end Kernel.DescribeProof.HeldReferences
