module

public import Whitefoot.Rows

/-!
# A call made in place is passed values only (part L8)

A row that carries a call out itself applies an operation, and it goes on only
from operands that are values (`withExpr`): one on a reference stops, for a
reason of no modeled part (`StuckOwners.lean`). So a return of such a call has
no reference parameter, and the history it is read in ends with the records of
the call's own evaluation, a first part of the calling row's events
(`CalledInPlace`, `RowWalks.lean`). An item that has a row apply an operation
to a reference states also which root of that history its parameter is read at.
-/

@[expose] public section


namespace Kernel

theorem ownedAll_eq {hs : List Held} : ∀ {vs : List Owned}, ownedAll hs = some vs → hs = vs.map Held.owned := by
  induction hs with
  | nil =>
    intro vs h
    cases h
    rfl
  | cons h hs ih =>
    intro vs ok
    cases h with
    | ref _ | range _ _ => cases ok
    | owned v =>
      cases ht : ownedAll hs with
      | none => simp [ownedAll, ht] at ok
      | some ws =>
        simp only [ownedAll, ht, Option.map_some, Option.some.injEq] at ok
        subst ok
        rw [ih ht, List.map_cons]

/-- No operand of an operation that a row goes on from is a reference. -/
theorem ownedAll_values {hs : List Held} {vs : List Owned} (ok : ownedAll hs = some vs) {h : Held}
    (mem : h ∈ hs) : ∃ v, h = .owned v := by
  rw [ownedAll_eq ok] at mem
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp mem
  exact ⟨v, rfl⟩

end Kernel
