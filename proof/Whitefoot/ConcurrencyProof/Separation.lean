import Whitefoot.ConcurrencyLemmas

/-!
# Block R1 of part L12's proofs (#830)

Proves `StartedStrandIsolated` and `PermissionSeparates`, each as `x_of (h₁ :
S₁) … : X` with `X` left open in `theorems.txt`. May take as premises: the
frame statements, the invariants, `ReachableWellFormed`
(`research/investigations/spec-redesign/LEAN-L12-PROOF.md`, section 7). Its
proof takes the shared statements of `ConcurrencyLemmas.lean` as premises and
splits no step function by cases; the host's two steps come to it
as cases of an induction over `Reaches` (`StepSource`).
-/
