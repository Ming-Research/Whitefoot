module

public import Whitefoot.ConcurrencyProof.JoinAvailable
public import Whitefoot.ConcurrencyProof.JoinChildLocal
public import Whitefoot.ConcurrencyProof.JoinChildSources
public import Whitefoot.ConcurrencyProof.JoinFrozen
public import Whitefoot.ConcurrencyProof.JoinInputs
public import Whitefoot.ConcurrencyProof.JoinLaunchInputs
public import Whitefoot.ConcurrencyProof.JoinObjectInputs
public import Whitefoot.ConcurrencyProof.JoinObjects
public import Whitefoot.ConcurrencyProof.JoinOrder
public import Whitefoot.ConcurrencyProof.JoinPaths
public import Whitefoot.ConcurrencyProof.JoinReduce
public import Whitefoot.ConcurrencyProof.JoinReplay
public import Whitefoot.ConcurrencyProof.JoinSegments
public import Whitefoot.ConcurrencyProof.JoinSiblingsApart
public import Whitefoot.ConcurrencyProof.JoinStart
public import Whitefoot.ConcurrencyProof.JoinStorage
public import Whitefoot.ConcurrencyProof.JoinWords
public import Whitefoot.ConcurrencyProof.MemberJoin
public import Whitefoot.ConcurrencyProof.MemberPrefixInduction
public import Whitefoot.ConcurrencyProof.MemberPrefixes
public import Whitefoot.ConcurrencyProof.MemberTransfer
public import Whitefoot.ConcurrencyProof.ObjectRoots
public import Whitefoot.ConcurrencyProof.ReplayAccess
public import Whitefoot.ConcurrencyProof.ReplayAdvance
public import Whitefoot.ConcurrencyProof.ReplayEntry
public import Whitefoot.ConcurrencyProof.ReplayRelease
public import Whitefoot.ConcurrencyProof.ReplayStorage

/-! # Member comparison from ordinary steps and ordered joins -/

@[expose] public section

namespace Kernel

theorem memberJoinInputs : MemberJoinInputs :=
  memberJoinInputs_of memberChildSources memberChildLocal memberJoinLaunchInputs memberJoinSiblingsApart

theorem memberJoinObjects : MemberJoinObjects :=
  memberJoinObjects_of objectRootSteps absentRootsEmpty joinChildrenFresh
    joinObjectInputsHold joinFrozenAgree joinWordsAgree

theorem memberJoinReplay : MemberJoinReplay :=
  memberJoinReplay_of memberReplayEntry memberReplayAccess memberReplayControl
    memberReplayCleanup memberReplayStorage

theorem memberJoinOrder : MemberJoinOrder :=
  memberJoinOrder_of memberJoinStart memberJoinPaths memberJoinInputs memberJoinObjects
    memberJoinSegments memberJoinStorage memberChildSources

theorem memberJoinTransfers : MemberJoinTransfers :=
  memberJoinTransfers_of memberJoinLaunch memberJoinAvailable memberJoinReduce memberJoinReplay
    memberJoinOrder

theorem memberPrefixPositions : MemberPrefixPositions :=
  memberPrefixInduction memberStepTransfers memberJoinTransfers

theorem memberPrefixesMatch : MemberPrefixesMatch :=
  memberPrefixesMatch_of_positions memberPrefixPositions

#print axioms memberPrefixesMatch

end Kernel
