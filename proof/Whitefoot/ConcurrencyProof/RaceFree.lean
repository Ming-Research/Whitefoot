import Whitefoot.ConcurrencyLemmas

/-!
# Block R2 of part L12's proofs (#831)

Proves `ChapterTwelveRaceFree`, each as `x_of (h₁ : S₁) … : X` with `X` left
open in `theorems.txt`. May take as premises: `StartedStrandIsolated`,
`PermissionSeparates`, `AtomicExclusive`, the invariants,
`ReachableWellFormed`; `HappensBeforeStrict` is proved, and so are the first
two, in `Separation.lean`, and `FrozenNeverChanges`, in
`MemberObjectPlaces.lean`
(`research/investigations/spec-redesign/LEAN-L12-PROOF.md`, section 7). Its
proof takes the shared statements of `ConcurrencyLemmas.lean` as premises and
splits no step function by cases; the host's two steps come to it
as cases of an induction over `Reaches` (`StepSource`).
-/
