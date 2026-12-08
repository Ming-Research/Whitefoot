import Whitefoot.ConcurrencyLemmas

/-!
# Block F2 of part L12's proofs (#825)

Proves each frame statement's part for the class of objects
(`FrameWritesObjects`, `FrameRecordsObjects`, `FrameRepeatsObjects`):
creation, share, close, scope exit, the beginning and end of an atomic
statement, an owed release or end of life, and the steps of a begun statement,
each as `x_of (h₁ : S₁) … : X` with `X` left open in `theorems.txt`. May take
as premises: nothing
(`research/investigations/spec-redesign/LEAN-L12-PROOF.md`, section 7). Its
proof splits the step function by cases, so it is written after part L6's
model (#494) has merged.
-/
