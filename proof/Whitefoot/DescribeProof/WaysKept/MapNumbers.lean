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
      rintro _ rfl
      cases a with
      | range b es keys => exact ⟨b, es, keys, rfl⟩
      | _ => simp [EntriesWord.ofView, Option.bind_eq_some_iff] at view
    | none =>
      obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
      try dsimp only at found
      split at found
      · obtain ⟨_, same, found⟩ := Option.bind_eq_some_iff.1 found
        cases Option.some.inj found
        have eq := eq_of_beq (Bool.and_eq_true_iff.1 (of_guard_some same)).2
        exact ⟨rfl, congrArg (fun d => Held.ref d ks) eq.symm, by simp⟩
      · cases found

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
  unfold RangeSource.numberAtMap at found ⊢
  simp only [Option.bind_some] at found ⊢
  obtain ⟨ok, guard1, rest⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨z, word, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, check, eq⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj eq
  refine ⟨?_, ?_, x, rfl, of_guard_some check, ?_⟩
  · split at word
    · obtain ⟨_, _, saved⟩ := Option.bind_eq_some_iff.mp word
      exact (saved_at saved).1
    · obtain ⟨_, _, word⟩ := Option.bind_eq_some_iff.mp word
      obtain ⟨_, guard2, word⟩ := Option.bind_eq_some_iff.mp word
      obtain ⟨_, _, word⟩ := Option.bind_eq_some_iff.mp word
      cases Option.some.inj word
      exact (Option.some.inj (eq_of_beq (of_guard_some guard2))).symm
  · split <;> rename_i cond
    · rw [if_pos cond] at word
      obtain ⟨_, _, saved⟩ := Option.bind_eq_some_iff.mp word
      exact (saved_at saved).2.1
    · rw [if_neg cond] at word
      obtain ⟨_, view, word⟩ := Option.bind_eq_some_iff.mp word
      obtain ⟨_, _, word⟩ := Option.bind_eq_some_iff.mp word
      obtain ⟨_, _, word⟩ := Option.bind_eq_some_iff.mp word
      cases Option.some.inj word
      exact view
  · intro y yes
    exact Option.bind_eq_some_iff.mpr ⟨ok, guard1, Option.bind_eq_some_iff.mpr
      ⟨_, word, Option.bind_eq_some_iff.mpr ⟨(), by simp [yes], rfl⟩⟩⟩

private theorem unique {p' : Place} {root' : σ.Ty} {a b : Option Owned} {z : EntriesWord}
    (first : src.numberAtMap σ (some p) none (some cap) ty (some root) a path = some w)
    (other : src.numberAtMap σ (some p') none (some cap) ty (some root') b path = some z) :
    z = w := by
  have one := (candidate first).2.1
  have two := (candidate other).2.1
  split at one
  · next e => rw [if_pos e] at two; exact held_inj (two.trans one.symm)
  · next e => rw [if_neg e] at two; exact Option.some.inj (two.symm.trans one)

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

end Kernel.WaysKept.MapPaths
