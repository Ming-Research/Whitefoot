import Whitefoot.CleanupTransfers

/-!
# Block M2b of part L12's proofs (#1870)

Proves `TakenReordersToSerial`, piece 2, by `Confluence.Exchanges.rearrange`
through `drainedExchanges_of`, as `x_of (h₁ : S₁) … : X` with `X` left open in
`theorems.txt`. May take as premises: `CleanupTransfers`, `OrdersReadBack`, the
frame statements, `PermissionSeparates`, `ChapterTwelveRaceFree`, the
invariants (`research/investigations/spec-redesign/LEAN-L12-PROOF.md`, section
7). Its proof takes the shared statements of `ConcurrencyLemmas.lean` and
`CleanupTransfers.lean` as premises and splits no step function by cases; the
host's two steps come to it as cases of an induction over `Reaches`
(`StepSource`).
-/
