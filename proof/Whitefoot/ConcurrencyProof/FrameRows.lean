import Whitefoot.ConcurrencyLemmas

/-!
# Block F1 of part L12's proofs (#824)

Proves each frame statement's part for the class of rows (`FrameWritesRows`,
`FrameRecordsRows`, `FrameRepeatsRows`): a row that goes on, calls, makes a
tail transfer, returns, makes a host call, takes an input or ends the
execution, a strand at a host call, and the host's production of an outcome
and termination, each as `x_of (h₁ : S₁) … : X` with `X` left open in
`theorems.txt`. May take as premises: nothing
(`research/investigations/spec-redesign/LEAN-L12-PROOF.md`, section 7). Its
proof splits the step function by cases.
-/
