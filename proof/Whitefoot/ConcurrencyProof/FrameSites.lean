import Whitefoot.ConcurrencyLemmas

/-!
# Block F3 of part L12's proofs (#826)

Proves the part of the frame statement of reads for the class of sites
(`FrameRepeatsSites`): an overlap site under either choice, a start, a join,
and the step of a strand that is joining, as `x_of (h₁ : S₁) … : X` with `X`
left open in `theorems.txt`. The frame statements of writes and records are
proved whole in `FrameStep.lean`. May take as
premises: nothing (`research/investigations/spec-redesign/LEAN-L12-PROOF.md`,
section 7). Its proof splits the step function by cases, so it is written
after part L6's model (#494) has merged.
-/
