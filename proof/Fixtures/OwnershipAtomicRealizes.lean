import Fixtures.OwnershipAtomic
import Fixtures.BoundContextSchedules
import Whitefoot.WalkRealizes

/-!
# The first case's transcription realizes its program (#1224)

The fixtures' type property table is lawful (`cells_lawful`): every
subscript cell is injective below the capacity, a ring's slot `(h + i) mod c`
included, a slot within capacity stays within it, no row is a run of
segments, and no primitive type is a handle.
-/

namespace OwnFixture

open Kernel

/-- A property every row of `rows` and every default row has holds of the
row of every type. -/
private theorem row_all {p : TRow → Bool} (hd : ∀ t, p { name := t } = true) (hr : rows.all p = true)
    (t : T) : p (row t) = true := by
  unfold row
  cases h : rows.find? (·.name == t) with
  | none => exact hd t
  | some r => exact List.all_eq_true.mp hr r (List.mem_of_find?_eq_some h)

/-- No row of the table is a run of segments. -/
private theorem row_segmented (t : T) : (row t).segmented = false := by
  have h := row_all (p := fun r => !r.segmented) (fun _ => rfl) (by decide) t
  simpa using h

/-- No primitive row is a handle. -/
private theorem row_primitive_handle (t : T) (ht : (row t).primitive = true) : (row t).handle = false := by
  have h := row_all (p := fun r => !r.primitive || !r.handle) (fun _ => rfl) (by decide) t
  simpa [ht] using h

/-- Every subscript cell of the table says distinct offsets select distinct
slots. -/
private theorem subscriptOf_injective (t : T) : (subscriptOf t).injective = true := by
  unfold subscriptOf
  split <;> rfl

/-- `a mod c` for `a` below twice `c`. -/
private theorem mod_below_twice {a c : Nat} (h2 : a < 2 * c) : a % c = if a < c then a else a - c := by
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- A ring's slots `(h + i) mod c` of distinct offsets below `c` are
distinct. -/
private theorem ring_slot_inj {h c i k : Nat} (hi : i < c) (hk : k < c)
    (heq : (h + i) % c = (h + k) % c) : i = k := by
  have hc : 0 < c := by omega
  have hr : h % c < c := Nat.mod_lt _ hc
  rw [Nat.add_mod h i, Nat.add_mod h k, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hk,
    mod_below_twice (show h % c + i < 2 * c by omega), mod_below_twice (show h % c + k < 2 * c by omega)] at heq
  generalize h % c = r at heq hr
  split at heq <;> split at heq <;> omega

/-- `c == 0` is false where some offset lies below `c`. -/
private theorem beq_zero_false {i c : Nat} (hi : i < c) : (c == 0) = false := by
  cases c with
  | zero => omega
  | succ _ => rfl

/-- The fixtures' cells are lawful [TYPE-12]. -/
theorem cells_lawful : LawfulCells cells := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t _ h c n hn i k hi hk heq
    change (subscriptOf t).slot h c i = (subscriptOf t).slot h c k at heq
    unfold subscriptOf at heq
    by_cases hring : (row t).ring = true
    · rw [if_pos hring] at heq
      dsimp only at heq
      rw [beq_zero_false (show i < c by omega)] at heq
      simp only [Bool.false_eq_true, ↓reduceIte] at heq
      exact ring_slot_inj (by omega) (by omega) heq
    · rw [if_neg hring] at heq
      exact heq
  · intro t _ h c i hi
    change (subscriptOf t).slot h c i < c
    unfold subscriptOf
    by_cases hring : (row t).ring = true
    · rw [if_pos hring]
      dsimp only
      rw [beq_zero_false hi]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact Nat.mod_lt _ (by omega)
    · rw [if_neg hring]
      exact hi
  · intro t _
    exact subscriptOf_injective t
  · intro t _
    exact subscriptOf_injective t
  · intro t ht
    change (row t).segmented = true at ht
    rw [row_segmented] at ht
    cases ht
  · intro t ht
    exact row_primitive_handle t ht

#standard_axioms_only OwnFixture.cells_lawful

end OwnFixture
