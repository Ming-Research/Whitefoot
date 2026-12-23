import Whitefoot.ConcurrencyLemmas

/-!
# Block X of part L12's proofs (#832)

Proves `StepsExchange`, `StepsExchangeDiamond` and `OrdersReadBack`, each as
`x_of (h₁ : S₁) … : X` with `X` left open in `theorems.txt`. May take as
premises: the frame statements, among them what a step's events decide
(`FrameFromEvents`, proved in `FrameReads.lean`), and
`EventsStayWithTheirStrand`, proved in `DeterminismSteps.lean`
(`research/investigations/spec-redesign/LEAN-L12-PROOF.md`, section 7).
`StepSquare.commute` gives the two steps in either order where each reads
alike after the other, so what is left of the two exchange statements is that
independent steps do (`ReadsAgree`). Its proof takes the shared statements of `ConcurrencyLemmas.lean` as premises and
splits no step function by cases; the host's two steps come to it
as cases of an induction over `Reaches` (`StepSource`).
-/
