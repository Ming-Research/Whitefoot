import Whitefoot.PlaceTypes
import Whitefoot.DescribeProof.WaysKept.Slots

/-!
# Reading an offset of a stored window in both chapters [WIN-1]

The state can bound a measure by the constant capacity. The machine
keeps the actual length. Only the implication from successful lookup
to admission by the actual length is needed at the first store.
-/

namespace Kernel

variable {T : Type}

namespace WaysKept

/-- The original physical slot is the one a shortening would have to
consume. Even where the symbolic length is capped, the machine length
after the call still admits the offset of a surviving reference. -/
theorem window_survives {σ : StateSetting} {tc : TypeCells T} {placeTy : σ.Ty → Option T}
    (layout : WindowSteps σ tc placeTy) {history : History} {root : Root} {i : Nat} {held : Held}
    (valid : refValid history root = true) (bound : lastBind history root = some (i, heldPlaces held, held.support))
    {p q : Place} (along : LiesAlong held q) {t : σ.Ty} {u : T} (known : placeTy t = some u)
    (window : tc.window u = true) {a : Owned} {z : Int} {k h c l l' : Nat}
    (selected : σ.slot t a z = some k) (above : (p.below (σ.toRelSetting.slotPath t k)).covers q = true)
    (head : a.wordAt Layout.head = some h) (cap : a.wordAt Layout.cap = some c)
    (len : a.wordAt Layout.len = some l)
    (lost : ∀ j, l' ≤ j → j < l →
      ConsumedSince history i (p.below [Layout.slots, (tc.subscript u).slot h c j])) :
    z.toNat < l' := by
  obtain ⟨path, _, physical, inside⟩ := layout.physical t u a z k known selected
  refine Nat.lt_of_not_ge fun le => ?_
  have gone := lost z.toNat le (inside window l len)
  rw [physical h c head cap, ← path] at gone
  exact not_consumed valid bound along above gone

end WaysKept
end Kernel
