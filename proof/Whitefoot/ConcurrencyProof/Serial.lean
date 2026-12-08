import Whitefoot.ConcurrencyLemmas

/-!
# Block M1 of part L12's proofs (#833)

Proves `SerialMatchesInOrder`, piece 1 of the simulation, each as `x_of (h₁ :
S₁) … : X` with `X` left open in `theorems.txt`. May take as premises: the
frame statements, the invariants, `ReachableWellFormed`
(`research/investigations/spec-redesign/LEAN-L12-PROOF.md`, section 7). Its
proof splits the step function by cases, so it is written after part L6's
model (#494) has merged.
-/
