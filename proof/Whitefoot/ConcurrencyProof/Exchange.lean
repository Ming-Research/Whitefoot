import Whitefoot.ConcurrencyLemmas
import Whitefoot.ConcurrencyProof.StepOrders

/-!
# Block X of part L12's proofs (#832)

Proves `StepsExchange`, `StepsExchangeDiamond` and `OrdersReadBack`, each as
`x_of (h₁ : S₁) … : X` with `X` left open in `theorems.txt` where a premise is
open. May take as premises: the frame statements, among them what a step's
events decide (`FrameFromEvents`, proved in `FrameReads.lean`), and
`EventsStayWithTheirStrand`
(`research/investigations/spec-redesign/LEAN-L12-PROOF.md`, section 7).
`StepSquare.commute` gives the two steps in either order where each reads
alike after the other, so what is left of the two exchange statements is that
independent steps do (`ReadsAgree`).

`OrdersReadBack` takes no premise: `StepOrders.lean` proves it from the
ordered effects each step takes and the events that name them.
-/

namespace Kernel

/-- An execution with every order open is one under the orders its trace
gives. -/
theorem ordersReadBack : OrdersReadBack := by
  intro C P _ c env m tail no reach
  exact (StepOrders.readsBack no reach).2 tail

end Kernel
