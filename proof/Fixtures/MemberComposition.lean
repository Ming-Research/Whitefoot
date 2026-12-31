import Whitefoot.SafetyProof.MemberEntry
import Whitefoot.ConcurrencyProof.JoinReplay
import Whitefoot.ConcurrencyProof.ReplayEntry
import Whitefoot.ConcurrencyProof.ReplayAccess
import Whitefoot.ConcurrencyProof.ReplayAdvance
import Whitefoot.ConcurrencyProof.ReplayRelease
import Whitefoot.ConcurrencyProof.ReplayStorage
import Whitefoot.ConcurrencyProof.JoinInputs
import Whitefoot.ConcurrencyProof.JoinChildSources
import Whitefoot.ConcurrencyProof.JoinChildLocal
import Whitefoot.ConcurrencyProof.JoinLaunchInputs
import Whitefoot.ConcurrencyProof.JoinSiblingsApart
import Whitefoot.ConcurrencyProof.JoinObjects
import Whitefoot.ConcurrencyProof.ObjectRoots
import Whitefoot.ConcurrencyProof.JoinObjectInputs
import Whitefoot.ConcurrencyProof.JoinFrozen
import Whitefoot.ConcurrencyProof.JoinWords
import Whitefoot.ConcurrencyProof.JoinOrder
import Whitefoot.ConcurrencyProof.JoinStart
import Whitefoot.ConcurrencyProof.JoinPaths
import Whitefoot.ConcurrencyProof.JoinSegments
import Whitefoot.ConcurrencyProof.JoinStorage
import Whitefoot.ConcurrencyProof.MemberJoin
import Whitefoot.ConcurrencyProof.JoinAvailable
import Whitefoot.ConcurrencyProof.JoinReduce

/-! A member with the isolated execution and access evidence in
`MemberFacts` can take its next step through a nested join too. -/

namespace OverlapAttempts.MemberComposition
open Kernel

theorem replay : MemberJoinReplay :=
  memberJoinReplay_of memberReplayEntry memberReplayAccess memberReplayControl
    memberReplayCleanup memberReplayStorage

theorem inputs : MemberJoinInputs :=
  memberJoinInputs_of memberChildSources memberChildLocal memberJoinLaunchInputs memberJoinSiblingsApart

theorem objects : MemberJoinObjects :=
  memberJoinObjects_of objectRootSteps absentRootsEmpty joinChildrenFresh joinObjectInputsHold
    joinFrozenAgree joinWordsAgree

theorem ordered : MemberJoinOrder :=
  memberJoinOrder_of memberJoinStart memberJoinPaths inputs objects memberJoinSegments
    memberJoinStorage memberChildSources

theorem joins : MemberJoinTransfers :=
  memberJoinTransfers_of memberJoinLaunch memberJoinAvailable memberJoinReduce replay ordered

theorem taken : TakenMemberStepsDefined := MemberEntry.actual joins

#print axioms replay
#print axioms inputs
#print axioms objects
#print axioms ordered
#print axioms joins
#print axioms taken

end OverlapAttempts.MemberComposition
