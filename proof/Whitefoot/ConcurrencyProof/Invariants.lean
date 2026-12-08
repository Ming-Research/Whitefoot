import Whitefoot.ConcurrencyLemmas

/-!
# Block I of part L12's proofs (#827)

Proves this part's invariants: `MembersJoinedByStarter`,
`HolderPrefixesMembers`, `ReferencesStayInContext` and `HeldObjectsLive`, each
as `x_of (h₁ : S₁) … : X` with `X` left open in `theorems.txt`. May take as
premises: the frame statements (`FrameWrites`, `FrameRecords`,
`FrameRepeats`); `ReachableWellFormed` and `CreationFresh` of part L1
(`research/investigations/spec-redesign/LEAN-L12-PROOF.md`, section 7). Its
proof splits the step function by cases, so it is written after part L6's
model (#494) has merged.
-/
