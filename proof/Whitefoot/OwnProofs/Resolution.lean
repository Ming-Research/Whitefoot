import Whitefoot.OwnProofs.Consequences

/-!
# Part L4, block G, part 2. First-event places [REF-1]

`FirstEventReady` gives holder validity and projected owner liveness
from `running_event_not_rejected` with an empty prefix. The domain of
`ResolveAgreesWithConcretize` is the same, including source operands
and substituted writes. The resolution proof may use `FramesAgree`
and `concretize_of_resolvePlace`.
-/
