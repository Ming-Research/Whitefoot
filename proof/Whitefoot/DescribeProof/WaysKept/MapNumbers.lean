import Whitefoot.DescribeProof.WaysKept.MapPaths
import Whitefoot.StateProof.EntriesWord
import Whitefoot.StateProof.Entry

/-! # Reconstructing a selected number from the same physical map (#2316) -/

namespace Kernel.WaysKept.MapPaths

open StateProof StateProof.HeaderPlaces StateProof.PlacesAgree

variable {σ : StateSetting} {s t : Store} {h : Held} {w : EntriesWord}
  {src : RangeSource} {p : Place} {parent : Option Held} {cap : Held}
  {ty : Option σ.Ty} {root : σ.Ty} {path pre : SPath}

/-- The suffix of a saved scalar fixes its map even without the original view. -/
theorem saved_at (found : EntriesWord.saved σ (some p) parent ty h = some w) :
    w.map = p ∧ w.held = h ∧ (∀ a, parent = some a → ∃ b es ks, a = .range b es ks) := by
  unfold EntriesWord.saved at found
  obtain ⟨_, he, found⟩ := Option.bind_eq_some_iff.1 found
  cases he
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
  cases h with
  | owned _ | range _ _ _ => cases found
  | ref q ks =>
    cases parent with
    | some a =>
      obtain ⟨u, view, found⟩ := Option.bind_eq_some_iff.1 found
      obtain ⟨_, same, found⟩ := Option.bind_eq_some_iff.1 found
      cases Option.some.inj found
      have both := Bool.and_eq_true_iff.1 (of_guard_some same)
      refine ⟨eq_of_beq both.1, eq_of_beq both.2, ?_⟩
      intro a' eq
      cases Option.some.inj eq
      cases a with
      | range b es keys => exact ⟨b, es, keys, rfl⟩
      | _ => simp [EntriesWord.ofView] at view
    | none =>
      obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
      try dsimp only at found
      split at found
      · obtain ⟨_, same, found⟩ := Option.bind_eq_some_iff.1 found
        cases Option.some.inj found
        have eq := eq_of_beq (Bool.and_eq_true_iff.1 (of_guard_some same)).2
        exact ⟨rfl, congrArg (fun d => Held.ref d ks) eq.symm, by simp⟩
      · cases found

private theorem guard_exists (P : Prop) [Decidable P] :
    (∃ x, (guard P : Option Unit) = some x) ↔ P := by
  by_cases ok : P <;> simp [guard, ok]

/-- A successful owned lookup fixes the physical map and the word.
The last guard is the only one that examines the value. -/
private theorem candidate {a : Option Owned}
    (found : src.numberAtMap σ (some p) none (some cap) ty (some root) a path = some w) :
    w.map = p ∧ (if path.isEmpty then w.held = cap else
      ty.bind (fun u => EntriesWord.ofView σ u cap path) = some w) ∧
    ∃ x, a = some x ∧ w.inMap x = true ∧ ∀ y, w.inMap y = true →
      src.numberAtMap σ (some p) none (some cap) ty (some root) (some y) path = some w := by
  cases ty with
  | none => simp [RangeSource.numberAtMap] at found
  | some u =>
  cases a with
  | none => simp [RangeSource.numberAtMap] at found
  | some x =>
  cases empty : path.isEmpty with
  | true =>
    cases saved : EntriesWord.saved σ (some p) none (some root) cap with
    | none => simp [RangeSource.numberAtMap, empty, saved] at found
    | some z =>
      obtain ⟨map, held, _⟩ := saved_at saved
      simp [RangeSource.numberAtMap, empty, saved, Option.bind_eq_some_iff, guard_exists] at found
      obtain ⟨proj, scalar, valid, rfl⟩ := found
      refine ⟨map, by simp [held], x, rfl, valid, ?_⟩
      intro y good
      simp [RangeSource.numberAtMap, empty, saved, good, Option.bind_eq_some_iff, guard_exists]
      exact ⟨proj, scalar⟩
  | false =>
    cases view : EntriesWord.ofView σ u cap path with
    | none => simp [RangeSource.numberAtMap, empty, view] at found
    | some z =>
      simp [RangeSource.numberAtMap, empty, view, Option.bind_eq_some_iff, guard_exists] at found
      obtain ⟨proj, place, keyed, valid, rfl⟩ := found
      refine ⟨place.symm, by simp [view], x, rfl, valid, ?_⟩
      intro y good
      simp [RangeSource.numberAtMap, empty, view, good, Option.bind_eq_some_iff, guard_exists]
      exact ⟨proj, place, keyed⟩

private theorem unique {p' : Place} {root' : σ.Ty} {a b : Option Owned} {z : EntriesWord}
    (first : src.numberAtMap σ (some p) none (some cap) ty (some root) a path = some w)
    (other : src.numberAtMap σ (some p') none (some cap) ty (some root') b path = some z) :
    z = w := by
  have one := (candidate first).2.1
  have two := (candidate other).2.1
  split at one
  · next e => rw [ite_eq_left e] at two; exact held_inj (two.trans one.symm)
  · next e => rw [ite_eq_right e] at two; exact Option.some.inj (two.symm.trans one)

/-- Direct and wildcard hits also occur in the recursive search. -/
private theorem witness (laws : StateLaws σ) {a : Owned}
    (found : src.numberUnder σ (some p) none (some cap) ty (some root) (some a) path pre = some w) :
    ∃ r x el, (r, x, el) ∈ valuesBelow σ false a root pre ∧
      src.numberAtMap σ (some (p.below r)) none (some cap) ty (some el) (some x) path = some w := by
  have direct : ∀ r el, (r, el) ∈ wildParts σ false (some a) root pre →
      src.numberAtMap σ (some (p.below r)) none (some cap) ty (some el) (a.at? r) path = some w →
      ∃ x, (r, x, el) ∈ valuesBelow σ false a root pre ∧
        src.numberAtMap σ (some (p.below r)) none (some cap) ty (some el) (some x) path = some w := by
    intro r el mem hit
    obtain ⟨x, at_, _, _⟩ := (candidate hit).2.2
    rw [at_] at hit
    exact ⟨x, below_listed laws (T := []) (x := (r, el)) (by simpa using mem) at_, hit⟩
  unfold RangeSource.numberUnder at found
  rcases Growing.orElse_cases found with hit | hit
  · unfold RangeSource.numberFor at hit
    split at hit
    · next empty =>
      cases pre with
      | cons => cases empty
      | nil =>
        obtain ⟨x, mem, at_⟩ := direct [] root (by simp [wildParts]) (by
          simpa [Place.below, Owned.at?] using hit)
        exact ⟨[], x, root, mem, at_⟩
    · simp [guard] at hit
      obtain ⟨⟨r, el⟩, mem, at_⟩ := List.exists_of_findSome?_eq_some hit
      obtain ⟨x, listed, checked⟩ := direct r el mem at_
      exact ⟨r, x, el, listed, checked⟩
  · simp [guard] at hit
    obtain ⟨⟨r, x, el⟩, mem, at_⟩ := List.exists_of_findSome?_eq_some hit
    exact ⟨r, x, el, mem, at_⟩

theorem owned_number (laws : StateLaws σ) (heads : HeadsKept s t h) (tables : TablesKept s t h)
    (held : w.held = h)
    (found : src.numberUnder σ (some p) none (some cap) ty (some root) (ownedAt s p) path pre = some w) :
    src.numberUnder σ (some p) none (some cap) ty (some root) (ownedAt t p) path pre = some w := by
  cases here : ownedAt s p with
  | none =>
    simp [RangeSource.numberUnder, RangeSource.numberFor, RangeSource.numberAtMap, here] at found
  | some a =>
  rw [here] at found
  obtain ⟨r, x, el, mem, hit⟩ := witness laws found
  obtain ⟨map, _, _, eq, valid, replace⟩ := candidate hit
  cases eq
  obtain ⟨b, y, there, listed, _, intact⟩ := member laws heads tables held map here mem valid
  rw [there]
  have fallback : (valuesBelow σ false b root pre).findSome? (fun (q, v, u) =>
      src.numberAtMap σ (some (p.below q)) none (some cap) ty (some u) (some v) path) = some w := by
    refine findSome?_eq_some _ _ ⟨(r, y, el), listed, replace y intact⟩ ?_
    rintro ⟨q, v, u⟩ _
    cases test : src.numberAtMap σ (some (p.below q)) none (some cap) ty (some u) (some v) path with
    | none => exact .inl test
    | some z => exact .inr (test.trans (congrArg some (unique hit test)))
  unfold RangeSource.numberUnder
  cases first : src.numberFor σ (some p) none (some cap) ty (some root) (some b) path pre with
  | none => exact fallback
  | some z =>
    have same : z = w := by
      unfold RangeSource.numberFor at first
      split at first
      · exact unique hit first
      · simp [guard] at first
        obtain ⟨⟨_, _⟩, _, ok⟩ := List.exists_of_findSome?_eq_some first
        exact unique hit ok
    rw [same]
    rfl

private def holds (s : Store) (h : Held) (w : EntriesWord) : Bool :=
  w.held == h && (ownedAt s w.map).any w.inMap

private theorem stored (tables : TablesKept s t h) (ok : holds s h w = true) : holds t h w = true := by
  obtain ⟨same, old⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨x, here, valid⟩ := (Option.any_eq_true _ _).mp old
  have fixed := tables w (eq_of_beq same) x here valid
  unfold Place.below at fixed
  rw [ownedAt_suffix] at fixed
  obtain ⟨y, there, table⟩ := Option.bind_eq_some_iff.mp fixed
  exact Bool.and_eq_true_iff.mpr ⟨same, (Option.any_eq_true _ _).mpr ⟨y, there, inMap_iff.mpr table⟩⟩

/-- The physical test also identifies a projected parent as a range. -/
theorem physical (laws : StateLaws σ) (heads : HeadsKept s t h) (tables : TablesKept s t h)
    {projected empty : Bool} {par : Held} {q : Place}
    (ok : numberAt σ s projected empty par ty h q p = true) :
    p.covers q = true ∧ (projected = true → ∃ b es ks, par = .range b es ks) ∧
      numberAt σ t projected empty par ty h q p = true := by
  unfold numberAt at ok ⊢
  simp only [Bool.and_eq_true] at ok ⊢
  obtain ⟨⟨shape, above⟩, ok⟩ := ok
  refine ⟨above, ?_, ⟨shape, above⟩, ?_⟩
  · rintro rfl
    obtain ⟨_, saved, _⟩ := (Option.any_eq_true _ _).mp ok
    exact (saved_at saved).2.2 par rfl
  cases projected with
  | true =>
    obtain ⟨u, saved, good⟩ := (Option.any_eq_true _ _).mp ok
    exact (Option.any_eq_true _ _).mpr ⟨u, saved, stored tables good⟩
  | false =>
    rcases Bool.or_eq_true_iff.mp ok with direct | below
    · obtain ⟨u, saved, good⟩ := (Option.any_eq_true _ _).mp direct
      exact Bool.or_eq_true_iff.mpr (.inl ((Option.any_eq_true _ _).mpr ⟨u, saved, stored tables good⟩))
    refine Bool.or_eq_true_iff.mpr (.inr ?_)
    cases ty with
    | none => cases below
    | some base =>
    cases here : ownedAt s p with
    | none => simp [here] at below
    | some a =>
    rw [here] at below
    obtain ⟨⟨r, x, el⟩, mem, hit⟩ := List.any_eq_true.mp below
    obtain ⟨u, saved, good⟩ := (Option.any_eq_true _ _).mp hit
    have map := (saved_at saved).1
    have atMap : ownedAt s u.map = some x := by
      rw [map, owned_below here]
      exact (valuesBelow_tags mem).1
    obtain ⟨same, valid⟩ := Bool.and_eq_true_iff.mp good
    rw [atMap] at valid
    obtain ⟨b, y, there, listed, _, _⟩ :=
      member laws heads tables (eq_of_beq same) map here mem valid
    rw [there]
    exact List.any_eq_true.mpr ⟨(r, y, el), listed, (Option.any_eq_true _ _).mpr
      ⟨u, saved, stored tables good⟩⟩

/-- A projected capture has one part per place even when a place is vacant. -/
private theorem projected_number {par : Held} {es : List Place} :
    src.numberUnder σ (some p) (some par) (some cap) ty (some root) (some (projectRange s es)) path pre =
    src.numberUnder σ (some p) (some par) (some cap) ty (some root) (some (projectRange t es)) path pre := by
  cases ty <;> cases path <;>
    simp [RangeSource.numberUnder, RangeSource.numberFor, RangeSource.numberAtMap, projectRange_count, guard, show (failure : Option Unit) = none from rfl]

theorem recompute (laws : StateLaws σ) (heads : HeadsKept s t h) (tables : TablesKept s t h)
    {par : Held} {memo : List (String × Option Held)}
    (parentAt : parentIn memo src.projection p = some par)
    (range : src.projection.isSome = true → ∃ b es ks, par = .range b es ks)
    (held : w.held = h)
    (found : src.number σ (some p) (src.projection.bind (contentIn memo)) (some cap) ty (some root)
      (src.stored (some p) (some par) s) path pre = some w) :
    src.number σ (some p) (src.projection.bind (contentIn memo)) (some cap) ty (some root)
      (src.stored (some p) (some par) t) path pre = some w := by
  cases proj : src.projection with
  | none =>
    simp only [RangeSource.number, RangeSource.stored, proj, Option.bind_none, Option.bind_some] at found ⊢
    exact owned_number laws heads tables held found
  | some name =>
    obtain ⟨b, es, ks, rfl⟩ := range (by simp [proj])
    simp only [parentIn, proj] at parentAt
    simp only [RangeSource.number, RangeSource.stored, proj, Option.bind_some, parentAt, captureContents] at found ⊢
    rw [projected_number (t := s)]
    exact found

end Kernel.WaysKept.MapPaths
