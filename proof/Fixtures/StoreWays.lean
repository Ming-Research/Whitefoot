import Fixtures.StateCounterexamples
import Fixtures.StatementInstances

/-!
# A path that names one place in a version and another in the store

The version of what a reference parameter refers to follows the store only at
what the state observes of it. Here `f(x: &Array, r: &Array)`, whose row writes
`x` and does not name `r`, is entered with both at one array, which holds two
elements. `set x^ = z;` replaces the array, and `r^` keeps the version of two
elements. After it `&r^[0]` names a slot in that version, and where `z` is empty
the store has no such element. A reference formed there would select no target.

The subscript owes a bound [OP-4]. A proof adds no read to the row [EFF-2].
Here neither the row nor the contract names the length, so the bound has to
hold for any value of the array's type, including the empty array in the
store. It does not. A requirement on the length would name it in the call's
comparison against the write through `x` [EFF-5]. `ActTaken` asks that the
version and the store lead to one place (`leadsAlike`), so the acts alone do
not reach such a reference.
-/

namespace StoreWays

open Kernel RelProbe StateProbe StateCounter StatementInstances

def σ : StateSetting := { cx with rowWrites := fun _ => [("x", { path := [] })] }

instance : DecidableEq σ.Ty := inferInstanceAs (DecidableEq T)

def refs : List (String × T × Bool) := [("x", T.ref (T.arr u64), true), ("r", T.ref (T.arr u64), true)]

def sig : EntrySig σ :=
  { fn := "f", params := refs, ctx := { params := refs.map fun (x, t, _) => (x, t) },
    contract := { params := ["x", "r"], result := "result", requires := [], ensures := [] } }

def entered : ArrivalAt σ :=
  let s := storeOf [("x", .ref (pl "obj")), ("r", .ref (pl "obj")), ("obj", .owned (arrV [1, 2]))]
  { store := s, entry := s, history := ([rootOf "x", rootOf "r"] : List Root), took := fun _ => none,
    place := fun y => some (if y == "x^" || y == "r^" then pl "obj" else pl y) }

def values (zs : List Int) : SValuation :=
  { base := fun y =>
      ([("entry x^", arrV [1, 2]), ("entry r^", arrV [1, 2]), ("z", arrV zs), ("i", u 0)] : List (String × Owned)).lookup y,
    own := fun _ => none, took := entered.took, place := entered.place }

def start : State σ := stateAtEntry σ sig

/-- `set x^ = z;` -/
def replaced (zs : List Int) : List (Act σ) := [.lit "z" (arrV zs) (T.arr u64), .write "x^" [] (.value "z") "x1"]

def taken (acts : List (Act σ)) (zs : List Int) : Bool :=
  (takeActs (values zs) start acts entered (values zs)).isSome

/-- Whether the path `r^[0]` leads to one place, the version's and the store's,
after the write, and whether the version has it. -/
def ways (zs : List Int) : Option (Bool × Bool) :=
  (takeActs (values zs) start (replaced zs ++ [.lit "i" (u 0) u64]) entered (values zs)).map fun (b, w) =>
    let st := start.applyAll (replaced zs ++ [.lit "i" (u 0) u64])
    (leadsAlike σ st w b "r^" [.index "i"], (placeUnder σ st w "r^" [.index "i"]).isSome)

/-- `&r^[0]` after the write. -/
def formed (zs : List Int) : List (Act σ) :=
  replaced zs ++ [.lit "i" (u 0) u64, .form "b" "r^" [.index "i"] (T.ref u64) none]

#guard start.WellFormed && start.actsFormed (formed []) && taken (replaced []) []
-- The version leads to a slot, and the store to none.
#guard ways [] == some (false, true)
#guard !taken (formed []) []
-- The control: an array that has the element.
#guard ways [5] == some (true, true) && taken (formed [5]) [5]

end StoreWays
