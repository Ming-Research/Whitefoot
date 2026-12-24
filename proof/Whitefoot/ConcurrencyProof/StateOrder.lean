import Whitefoot.ConcurrencyLemmas

/-!
# The orders on a shared object's state (#1932)

Proves `StatesOrdered`, as `statesOrdered_of (h₁ : S₁) … : StatesOrdered` with
the statement left open in `theorems.txt` until its premises are proved.
`RaceFree.lean` names the premises it may take.
-/
