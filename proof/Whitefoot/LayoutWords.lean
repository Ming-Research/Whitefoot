module

public import Whitefoot.Value

/-! # Numeric descriptor words of a stored value [WIN-1] -/

@[expose] public section


namespace Kernel

/-- The number a value holds at part `i`, whatever its width. -/
def Owned.numberAt (w : Owned) (i : Nat) : Option Nat :=
  match w.at? [i] with
  | some (.int _ _ z) => if 0 ≤ z then some z.toNat else none
  | _ => none

/-- The number a value holds at part `i`, where that is a `u64`. -/
def Owned.wordAt (w : Owned) (i : Nat) : Option Nat :=
  match w.at? [i] with
  | some (.int 64 false z) => if 0 ≤ z ∧ z < 2 ^ 64 then some z.toNat else none
  | _ => none

end Kernel
