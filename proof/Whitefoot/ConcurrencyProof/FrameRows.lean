import Whitefoot.ConcurrencyLemmas

/-!
# Block F1 of part L12's proofs (#824)

Proves the part of the frame statement of reads for the class of rows
(`FrameRepeatsRows`): a row that goes on, calls, makes a tail transfer,
returns, makes a host call, takes an input or ends the execution, a strand at
a host call, and the host's production of an outcome and termination, as
`x_of (h₁ : S₁) … : X` with `X` left open in `theorems.txt`. The frame
statements of writes and records are proved whole in `FrameStep.lean`, and
what a step's events decide in `FrameReads.lean`. Takes no statement as a
premise and rests on the shared lemmas of `FrameReads.lean`
(`research/investigations/spec-redesign/LEAN-L12-PROOF.md`, section 7). Its
proof splits the step function by cases.
-/
