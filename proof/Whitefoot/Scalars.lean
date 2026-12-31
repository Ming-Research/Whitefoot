module

public import Whitefoot.Value

/-!
# The scalars of a type (TYPE-1)

Which integers a width and a signedness hold. Value typing (`HasType`), the
cells chapter 7 reads (`TypeCells.scalar`) and the laws of those cells read
these definitions, so the three ask the same of a scalar.
-/

@[expose] public section


namespace Kernel

/-- Whether an integer lies in the range of its width and signedness. -/
def inRange (bits : Nat) (signed : Bool) (x : Int) : Bool :=
  if signed then decide (-((2 : Int) ^ (bits - 1)) ≤ x ∧ x < (2 : Int) ^ (bits - 1))
  else decide (0 ≤ x ∧ x < (2 : Int) ^ bits)

/-- Whether a value is an integer of a width and a signedness, in its range. -/
def Owned.isInt (bits : Nat) (signed : Bool) : Owned → Bool
  | .int b s x => b == bits && s == signed && inRange bits signed x
  | _ => false

/-- Whether a value is the value of `unit`. -/
def Owned.isUnit : Owned → Bool
  | .unit => true
  | _ => false

theorem Owned.isInt_iff {bits : Nat} {signed : Bool} {v : Owned} :
    v.isInt bits signed = true ↔ ∃ x, v = .int bits signed x ∧ inRange bits signed x = true := by
  constructor
  · intro h
    cases v with
    | int b s x =>
      simp only [Owned.isInt, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, rfl⟩, range⟩ := h
      exact ⟨x, rfl, range⟩
    | _ => cases h
  · rintro ⟨x, rfl, range⟩
    simp [Owned.isInt, range]

/-- One less than a positive `u64` is a `u64`. -/
theorem Owned.isInt_pred {b : Nat} {s : Bool} {x : Int} (pos : 0 < x.toNat)
    (h : (Owned.int b s x).isInt 64 false = true) : (Owned.int b s (x - 1)).isInt 64 false = true := by
  simp only [Owned.isInt, inRange, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨h.1, by omega, Int.lt_of_le_of_lt (Int.sub_le_self x (by decide)) h.2.2⟩

end Kernel
