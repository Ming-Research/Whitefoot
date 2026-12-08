import Whitefoot.ConcurrencyLemmas

/-!
# Block G1 of part L12's proofs (#828)

Proves `GuardHoldsAtEffect` and `GuardChangesOnlyByWrites`, each as `x_of (h₁
: S₁) … : X` with `X` left open in `theorems.txt`. May take as premises: the
frame statements (`research/investigations/spec-redesign/LEAN-L12-PROOF.md`,
section 7). Its proof splits the step function by cases, so it is written
after part L6's model (#494) has merged.
-/
