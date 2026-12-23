import Whitefoot.ConcurrencyLemmas

/-!
# Block G2 of part L12's proofs (#829)

Proves `ReadOnlyNeverWrites` and `AtomicExclusive`, each as
`x_of (h₁ : S₁) … : X` with `X` left open in `theorems.txt`. May take as
premises: the frame statements, the invariants, `ReachableWellFormed`
(`research/investigations/spec-redesign/LEAN-L12-PROOF.md`, section 7). Its
proof splits the step function by cases. `FrozenNeverChanges` is proved in
`MemberObjectPlaces.lean` (#1130), as an instance of `FrozenRootKept`.
-/
