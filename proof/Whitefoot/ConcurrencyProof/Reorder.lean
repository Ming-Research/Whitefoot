import Whitefoot.ConcurrencyLemmas

/-!
# Block M2 of part L12's proofs (#834)

Proves `TakenReordersToSerial` and `LateStepsLeave`, pieces 2 and 3, the first
by `Confluence.Exchanges.rearrange` through `exchanges_of`, each as `x_of (h₁
: S₁) … : X` with `X` left open in `theorems.txt`. May take as premises:
`StepsExchange`, `AlikeRespectsSteps`, `OrdersReadBack`, the frame statements,
`SerialMatchesInOrder`, `PermissionSeparates`, `ChapterTwelveRaceFree`, the
invariants (`research/investigations/spec-redesign/LEAN-L12-PROOF.md`, section
7). Its proof takes the shared statements of `ConcurrencyLemmas.lean` as
premises and splits no step function by cases; the host's two steps come to it
as cases of an induction over `Reaches` (`StepSource`).
-/
