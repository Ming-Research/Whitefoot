import Whitefoot.RowActsStatements.Arrivals
import Whitefoot.RowActsStatements.WriteComposition

namespace Kernel

/-- Each form of a statement's row takes the acts of its edge, to its next
arrival or its end. `FormsReachEdges` and `EdgesReachArrivals` give it. -/
def FormsTakeActs : Prop :=
  StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → EveryDescribed KeepsWays → ReferencesSelect →
    ReferentsTyped → ReferentsKnown → ReferentsLedAlike → EveryDescribed KeepsRootKeys → EveryDescribed WritesTake →
      ExpressionsTakeActs → OthersAndAtomic → GuardedStatesTyped →
      StartedCallsPrecede → HeaderPartsFollow → EveryDescribed FormsTake

end Kernel
