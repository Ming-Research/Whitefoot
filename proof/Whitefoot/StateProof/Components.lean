import Whitefoot.StateProof.Compose
import Whitefoot.StateProof.Entry
import Whitefoot.StateProof.Invariant
import Whitefoot.StateProof.ReadMap
import Whitefoot.StateProof.JoinParts
import Whitefoot.StateProof.Header
import Whitefoot.StateProof.Header.Invariants
import Whitefoot.StateProof.Header.Binder
import Whitefoot.StateProof.Header.Kept
import Whitefoot.StateProof.Header.Summaries
import Whitefoot.StateProof.Call
import Whitefoot.StateProof.CallReads
import Whitefoot.StateProof.CallWrites

namespace Kernel

open StateProof

theorem provedValueActsCovered : ValueActsCovered := ValueActs.valueActsCovered transfersExtend

theorem provedEdgeActsCovered : EdgeActsCovered := edgeActsCovered_of transfersExtend valuesForCovered

theorem provedEntryCovered : EntryCovered := entryCovered_of transfersExtend readMapMeans valuesForCovered

theorem provedJoinBoundsHold : JoinBoundsHold := joinBoundsHold_of transfersExtend

theorem provedJoinKeepsCovered : JoinKeepsCovered := joinKeepsCovered_of provedJoinBoundsHold transfersExtend

theorem provedHeaderCoversEveryIteration : HeaderCoversEveryIteration :=
  headerCoversEveryIteration_of headerExtends headerIterationsKept headerSummariesAgree
    headerBinderCovered headerInvariantsCovered

theorem provedCallReadMapAgrees : CallReadMapAgrees := callReadMapAgrees_of transfersExtend tableReads

theorem provedCallContinuationCovered : CallContinuationCovered :=
  callContinuationCovered_of readMapMeans callWritesCovered provedCallReadMapAgrees

theorem provedLocalInvariantHolds : LocalInvariantHolds := localInvariantHolds_of transfersExtend valuesForCovered readMapMeans

theorem provedUninhabitedBodyDerivesAll : UninhabitedBodyDerivesAll := uninhabitedBodyDerivesAll_of transfersExtend

end Kernel
