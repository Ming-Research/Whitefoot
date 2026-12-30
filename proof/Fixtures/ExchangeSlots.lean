import Whitefoot.DescribeProof.Expressions.ExchangeSlots

/-!
# Sibling slots of an exchange destination [OP-11]

A projection starts at physical slot 5. Its second element is slot 6,
not slot 1. A different parent at the same depth is not a sibling.
-/

namespace ExchangeSlotCases

open Kernel Kernel.DescribeProof

private def base := Place.binding ([], 0) "window"
private def slot (n : Nat) := base.below [2, 3, n]

private theorem original : ExchangeSlots base [slot 4, slot 5, slot 6] := by
  refine ⟨[2, 3], ?_⟩
  intro e mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩
  · exact ⟨6, rfl⟩

example (p : Place) (safe : p.covers ((slot 6).below [0]) = true → p = (slot 6).below [0])
    (over : p.covers (slot 5) = true) : p = slot 5 := by
  have slice : ExchangeSlots base [slot 5, slot 6] :=
    original.subset (fun _ mem => List.mem_cons_of_mem _ mem)
  exact slice.spares (e := slot 6) (by decide) (by decide) safe (slot 5) (by decide) over

example : [slot 5, slot 6][1]? = some (slot 6) ∧
    [slot 5, slot 6][1]? ≠ some (slot 1) ∧
    [slot 5, slot 6][2]? = none := by decide

private def other := base.below [2, 4, 5]
private def parent := base.below [2, 4]

example : other.overlaps (slot 6) = false ∧ parent.covers (slot 6) = false ∧
    parent.covers other = true ∧ parent ≠ other := by decide

example : ¬ ExchangeSlots base [other, slot 6] := by
  intro slots
  have eq := slots.spares (p := parent) (q := slot 6) (e := slot 6)
    (by decide) (by decide) (by decide) other (by decide) (by decide)
  exact (by decide : parent ≠ other) eq

end ExchangeSlotCases
