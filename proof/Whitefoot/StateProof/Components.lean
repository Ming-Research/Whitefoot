module

public import Whitefoot.StateProof.Compose
public import Whitefoot.StateProof.Entry
public import Whitefoot.StateProof.Invariant
public import Whitefoot.StateProof.ReadMap
public import Whitefoot.StateProof.JoinParts
public import Whitefoot.StateProof.Header
public import Whitefoot.StateProof.Header.Invariants
public import Whitefoot.StateProof.Header.Binder
public import Whitefoot.StateProof.Header.Kept
public import Whitefoot.StateProof.Header.Summaries
public import Whitefoot.StateProof.Call
public import Whitefoot.StateProof.CallReads
public import Whitefoot.StateProof.CallWrites

@[expose] public section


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
