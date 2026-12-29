import Whitefoot.SafetyProof.MemberLaunch
import Fixtures.MemberEntry

namespace Probe.MemberEntryCase
open Kernel Probe.Concurrency Probe.JoinHandleProof

/-- Include events inherited from the starter, even for the second sibling. -/
theorem outerHistory (i : Bool) :
    ∀ (j : Nat) (e : Event) (a : Access), (born i).trace[j]? = some e → b <+: e.origin → e.kind = .access a → False :=
  MemberEntry.birthHistory (birth i)

theorem innerHistory :
    ∀ (j : Nat) (e : Event) (a : Access), innerBirth.trace[j]? = some e → child <+: e.origin → e.kind = .access a → False :=
  MemberEntry.birthHistory childBirth

theorem batchOrder :
    (born true).joinsLater [0] = true ∧ (born true).joinsLater b = true ∧
    innerBirth.joinsLater child = true ∧ innerBirth.joinsLater [1, 1] = true ∧
    innerBirth.joinsLater [1, 2] = false ∧ 0 < (born true).trace.size ∧
    innerBirth.store.get? (v (child, 0) "r") ≠ some (.ref w) := by
  decide +kernel

/-- A second occurrence matters even when the set of object ids is unchanged. -/
theorem duplicateCount :
    handlesHeld (mach innerS) ([], 0) = 2 ∧
    handlesHeld (mach innerS) ([], 0) ≠ 1 := by
  decide +kernel

#check MemberEntry.sourceBirth

end Probe.MemberEntryCase
