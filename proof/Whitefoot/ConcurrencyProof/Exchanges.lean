import Whitefoot.ConcurrencyProof.DeterminismSteps
import Whitefoot.ConcurrencyProof.Exchange
import Whitefoot.ConcurrencyProof.FrameObjects
import Whitefoot.ConcurrencyProof.FrameRows
import Whitefoot.ConcurrencyProof.FrameSites

/-!
# The frame of reads and the exchange of independent steps (#779)

Joins the proofs of `FrameRepeats` for the three classes of steps, and gives
the exchange theorems (`Exchange.lean`) the two premises they are stated with.
It proves nothing of its own.
-/

namespace Kernel

/-- A step repeats where what it reads agrees. -/
theorem frameRepeats : FrameRepeats :=
  frameRepeats_of frameRepeatsRows frameRepeatsObjects frameRepeatsSites

/-- Two steps in a row that do not depend on each other exchange. -/
theorem stepsExchange : StepsExchange := stepsExchange_of frameRepeats eventsStayWithTheirStrand

/-- Two steps of one machine that do not depend on each other are taken in
either order. -/
theorem stepsExchangeDiamond : StepsExchangeDiamond :=
  stepsExchangeDiamond_of frameRepeats eventsStayWithTheirStrand

end Kernel
