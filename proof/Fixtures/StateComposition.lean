import Whitefoot.StateProof.Components

open Kernel

example : ValueActsCovered := provedValueActsCovered
example : EdgeActsCovered := provedEdgeActsCovered
example : EntryCovered := provedEntryCovered
example : JoinBoundsHold := provedJoinBoundsHold
example : JoinKeepsCovered := provedJoinKeepsCovered
example : HeaderCoversEveryIteration := provedHeaderCoversEveryIteration
example : CallReadMapAgrees := provedCallReadMapAgrees
example : CallContinuationCovered := provedCallContinuationCovered
example : LocalInvariantHolds := provedLocalInvariantHolds
example : UninhabitedBodyDerivesAll := provedUninhabitedBodyDerivesAll

#print axioms provedValueActsCovered
#print axioms provedEdgeActsCovered
#print axioms provedEntryCovered
#print axioms provedJoinBoundsHold
#print axioms provedJoinKeepsCovered
#print axioms provedHeaderCoversEveryIteration
#print axioms provedCallReadMapAgrees
#print axioms provedCallContinuationCovered
#print axioms provedLocalInvariantHolds
#print axioms provedUninhabitedBodyDerivesAll
