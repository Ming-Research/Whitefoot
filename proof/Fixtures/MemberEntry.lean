import Fixtures.AppendNested
import Fixtures.SoloPrefixes

namespace Probe.MemberEntryCase
open Kernel Probe.Concurrency Probe.JoinHandleProof

theorem outerPrefixes (i : Bool) :
    ¬ NoneTaken (born i) ∧ ∀ n,
      StepsAlone (program i) takeAll.solo b (fun _ => True) (born i) n →
      Local (program i) sites b n := by
  apply everyPrefix (birth i)
  exact ⟨6, by cases i <;> decide +kernel⟩

theorem innerPrefixes :
    ¬ NoneTaken innerBirth ∧ ∀ n,
      StepsAlone (program true) takeAll.solo child (fun _ => True) innerBirth n →
      Local (program true) sites child n :=
  everyPrefix childBirth ⟨3, by decide +kernel⟩

/-- At the inner launch only the starter has run since its own birth,
and only to launch its children. Its incoming facts do not depend on a
child's run. The actual launch binds the same external x in the child. -/
theorem parentEvidence :
    Local (program true) sites b (born true) ∧
    ¬ Race (born true).trace ∧ (born true).taken < innerBirth.taken ∧
    (born true).store.get? (v (b, 0) "r") = some (.ref x) ∧
    innerBirth.store.get? (v (child, 0) "r") = some (.ref x) ∧
    (∀ st ∈ innerBirth.strands, MemberResources innerBirth st) ∧
    (∀ st ∈ (written true).strands, MemberResources (written true) st) :=
  ⟨(outerPrefixes true).2 _ (.refl _), by unfold Race; decide +kernel,
    StrandSteps.taken_lt (src := .strand b) ((reached true).tail (s := .strand []) (launch true))
      nestedWrite.1, by decide +kernel, by decide +kernel, (innerPrefixes.2 _ (.refl _)).resources,
    fun _ mem => resources_of (by decide +kernel) mem⟩

end Probe.MemberEntryCase
