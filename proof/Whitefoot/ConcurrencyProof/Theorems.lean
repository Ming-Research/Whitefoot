module

public import Whitefoot.ConcurrencyProof.Observables

/-!
# Block Z of part L12's proofs (#822)

Once every other block has merged and part L1's `ReachableWellFormed` (#777)
is proved, writes each statement's theorem `x : X := x_of s₁ …` from the
blocks' `x_of` theorems and removes their files under `open/`
(`research/investigations/spec-redesign/LEAN-L12-PROOF.md`, sections 7
and 8). It proves nothing of its own and splits no step function by cases.
-/
