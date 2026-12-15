import Whitefoot.ConcurrencyLemmas

/-!
# Block F2 of part L12's proofs (#825)

Proves the part of the frame statement of reads for the class of objects
(`FrameRepeatsObjects`): creation, share, close, scope exit, the beginning and
end of an atomic statement, an owed release or end of life, and the steps of a
begun statement, as `x_of (h₁ : S₁) … : X` with `X` left open in
`theorems.txt`. The frame statements of writes and records are proved whole in
`FrameStep.lean`. May take
as premises: nothing
(`research/investigations/spec-redesign/LEAN-L12-PROOF.md`, section 7). Its
proof splits the step function by cases, so it is written after part L6's
model (#494) has merged.
-/
