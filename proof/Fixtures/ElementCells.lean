import Fixtures.Concurrency

/-!
# Members that accumulate elements of an array

The members of a histogram choose the element they accumulate as they run.
-/

namespace Probe.ElementCells

open Kernel Probe Probe.Concurrency

/-- An array of `u8` values. -/
def arr (xs : List Int) : Owned := .agg false 0 (Parts.ofList (xs.map fun x => some (u8 x)))

/-- `u8` addition that wraps. -/
def add : Owned → Owned → Owned
  | .int _ _ a, .int _ _ b => u8 ((a + b) % 256)
  | a, _ => a

/-- A histogram: each member adds 1 to the element of `h` its index names,
through a reference to the array. -/
def histogram (cells : ActId → List Cell) (ks : List Nat) : Script := ⟨[
  [ fun a => .write (v a "h") (.owned (arr [5, 6, 7, 8])) (.finish (.goto (0, 1))),
    fun a => .finish (.overlap
      (ks.map fun k => ((1, 0), [("h", .ref (v a "h")), ("k", .owned (u8 k))])) (cells a) (0, 2)),
    fun _ => .finish (.ret [statusOwned 0]) ],
  [ fun a => .read (v a "h") fun h => .read (v a "k") fun k =>
      match h, k with
      | .ref h _, .owned (.int _ _ k) =>
        let e : Place := ⟨h.root, h.path ++ [k.toNat]⟩
        .read e fun x =>
          match x with
          | .owned x => .write e (.owned (add x (u8 1))) (.finish (.goto (1, 1)))
          | _ => .outside "not a value"
      | _, _ => .outside "not a reference and an index",
    fun _ => .finish (.ret []) ]
]⟩

-- A site can list one element. Members that meet in another race on it.
#guard sameUnderBoth (histogram (fun a => [{ cell := at' a "h" 0, family := .op (u8 0) add }]) [0, 0, 1]) takeAll
#guard !raceFree (histogram (fun a => [{ cell := at' a "h" 0, family := .op (u8 0) add }]) [0, 1, 1]) takeAll

end Probe.ElementCells
