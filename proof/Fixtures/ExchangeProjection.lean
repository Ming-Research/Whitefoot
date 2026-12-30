import Fixtures.CallPremises

/-!
# The child offset, parent ordinal and physical exchange slot [OP-11]
-/

namespace StateCounter.ExchangeProjection

open Kernel RelProbe StateProbe CallPremises
open CallValues (list)

private def source : RangeSource := ⟨"p^", "slice", some "p", []⟩
private def slot (n : Nat) := (pl "xs").below (Layout.slotPath n)
private def parent := [slot 2, slot 0, slot 1]
private def child := [slot 0, slot 1]

/-- Replace the first operand in the projected version, then look up
the second operand through the slice, checking the part as rangeAddress does. -/
private def lookup (write offset : Nat) (xs : List Place) : Option (Place × Path) := do
  let initial := (exchanging 0 1).2.1.store
  let version ← (projectRange initial parent).setAt [write] (some (u 8))
  let cap := Held.range (pl "xs").run parent
  let slice := Held.range (pl "xs").run xs
  let pair ← source.address (elements true) (fun _ => some (Int.ofNat offset)) none
    (some cap) (some slice) (some (T.ref list)) (some version) [.index "j"]
  guard (version.partAt pair.2)
  return pair

-- Child 1 is physical slot 1 and parent ordinal 2, whether the first
-- write went to the same slot or its sibling.
#guard lookup 1 1 child == some (slot 1, [2])
#guard lookup 2 1 child == some (slot 1, [2])
#guard lookup 1 1 child != some (slot 1, [1])
#guard lookup 1 1 child != some (slot 2, [2])
#guard (lookup 1 2 child).isNone
#guard (lookup 1 1 [slot 0, (pl "other").below (Layout.slotPath 1)]).isNone
#guard lookup 1 1 child.reverse == some (slot 0, [1])

end StateCounter.ExchangeProjection
