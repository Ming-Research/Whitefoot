module

import all Init.Data.String.Search
import all Init.Data.String.Slice
public import Whitefoot.Literals
public import Whitefoot.TypeCells
public import Whitefoot.Prelude.Storage

@[expose] public section


namespace Kernel

/-- Read an array length using the list forms of the string traversals,
which the kernel can reduce when it executes the rows and symbolic code.
The equality keeps the entire decimal syntax of `String.toNat?`. -/
@[no_expose]
def arrayCount (s : String) : { n : Option Nat // n = s.toNat? } := by
  have h := Eq.refl s.toNat?
  conv at h =>
    lhs
    simp only [String.toNat?, String.Slice.toNat?, String.Slice.isNat,
      String.Slice.forIn_eq_forIn_toList, String.Slice.foldl_eq_foldl_toList, String.copy_toSlice]
  exact ⟨_, h⟩

/-- The provisional source rows read PRE-1's integer array construction
by name until the full source projection (#762) resolves its callee. -/
def arrayFilledRow (targs : List String) (xs : List Owned) : Except String Owned :=
  match targs, xs with
  | [t, n], [.int bits signed v] =>
    match (intSuffixes.find? (·.1 == t)).map (·.2), (arrayCount n).val with
    | some (b, s), some count =>
      if b == bits && s == signed then
        .ok (Prelude.arrayFilled count (.int bits signed v))
      else .error "array_filled's value is not of its element type"
    | _, _ => .error "array_filled's type arguments are outside the provisional rows"
  | _, _ => .error "array_filled takes an element type and a count, and one value"

/-- The direct subscript cell for the provisional rows and the second
program's arrays [TYPE-12]. No descriptor reads precede selection. -/
def directSubscript : Subscript :=
  { injective := true, reads := false, slot := fun _ _ i => i }

end Kernel
