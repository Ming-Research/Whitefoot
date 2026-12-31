module

public import Whitefoot.ConcurrencyProof.CleanupOwned
public import Whitefoot.ConcurrencyProof.OutsideHandles
public import Whitefoot.HandlePremises

/-!
# The premises on handles of shared objects

`HandlesFaithful` from what the rows, the creations and the views say of the
handles (`HandlePremises.lean`), over any code. The three facts it asks are
each proved in a module of its own: `CleanupOwned.lean` proves
`FrozenHoldsNoShared` and `CleanupOwned`, and `OutsideHandles.lean` proves
`MembersEndNoOutsideShared`.
-/

@[expose] public section


namespace Kernel

open OwnedCleanup (frozenHoldsNoShared_of cleanupOwned_of)

theorem frozenHandlesFollow : FrozenHandlesFollow :=
  fun _ _ _ _ _ _ reach made lists rows => frozenHoldsNoShared_of reach made lists rows

theorem cleanupHandlesFollow : CleanupHandlesFollow :=
  fun _ _ _ _ _ _ reach made lists rows counted => cleanupOwned_of reach made lists rows counted

theorem memberHandlesFollow : MemberHandlesFollow :=
  fun _ _ _ _ _ _ _ _ _ _ _ facts tells launch made lists =>
    membersEndNoOutsideShared_of facts tells launch made lists

theorem handlesFaithfulFollows : HandlesFaithfulFollows := by
  intro C P Q _ c env J T views made lists env' m within reach
  obtain ⟨⟨V, den, facts, tells, launch⟩, _⟩ := views env' m within reach
  have made := made env' m within reach
  have lists := lists env' m within reach
  exact ⟨membersEndNoOutsideShared_of facts tells launch made lists,
    frozenHoldsNoShared_of reach made lists facts.faithful.stayLocal,
    cleanupOwned_of reach made lists facts.faithful.stayLocal facts.faithful.counted⟩

end Kernel
