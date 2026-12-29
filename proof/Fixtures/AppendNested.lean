import Fixtures.AppendBirth

namespace Probe.MemberEntryCase
open Kernel Probe.Concurrency Probe.JoinHandleProof

def parent := go (program true) takeAll.solo b
def orderedInner := parent (born true)
def parentWrite := parent orderedInner
def resumed := parent (parent parentWrite)

theorem nestedWrite :
    stepBy (program true) takeAll (born true) b = some innerBirth ∧
    stepBy (program true) takeAll innerBirth child = some (written true) ∧
    stepBy (program true) takeAll.solo innerBirth child = some (aloneWrite true) ∧
    StepsAlone (program true) takeAll.solo child (fun _ => True) innerBirth (aloneWrite true) ∧
    (Wrote (written true) child child ∧ Wrote (aloneWrite true) child child ∧ Wrote parentWrite b child) ∧
    (child, { keyC with taken := false }) ∈ orderedInner.members ∧
    StepsAlone (program true) takeAll.solo b (fun _ => True) (born true) resumed ∧
    resumed.originOf b = b ∧ resumed.store.get? x = some (.owned (u8 9)) :=
  ⟨go_ok (by decide +kernel), go_ok (by decide +kernel), go_ok (by decide +kernel),
    .step _ (aloneWrite true) _ trivial (go_ok (by decide +kernel)) (.refl _),
    by unfold Wrote; decide +kernel, by decide +kernel,
    .step _ orderedInner _ trivial (go_ok (by decide +kernel))
      (.step _ parentWrite _ trivial (go_ok (by decide +kernel))
        (.step _ (parent parentWrite) _ trivial (go_ok (by decide +kernel))
          (.step _ resumed _ trivial (go_ok (by decide +kernel)) (.refl _)))),
    by decide +kernel⟩

/-- The same event needs both entries. Removing either keeps the place
reading and the trace fixed. -/
theorem twoViews :
    EnclosingCover sites.view sites.denotes (written true) child writeX ∧
    ¬ EnclosingCover (tables false true).view sites.denotes (written true) child writeX ∧
    ¬ EnclosingCover (tables true false).view sites.denotes (written true) child writeX := by
  constructor
  · let n := written true
    let i := n.trace.size - 1
    let e : Event := { strand := child, origin := child, kind := .access writeX }
    have cov : coveredInB sites (written true) = true := by decide +kernel
    have he : n.trace[i]? = some e := by unfold i n e; decide +kernel
    intro z k mem yes pre
    exact coveredIn_of_coveredInB cov i e writeX z k he rfl (by decide +kernel) mem yes pre
  constructor
  · intro h
    have bad := h b keyB (by decide +kernel) rfl ⟨[0], rfl⟩
    rcases bad with own | ⟨_, ext⟩
    · exact Bool.noConfusion (show false = true from own)
    · change ∃ u ∈ ([] : List (FootAccess Path')), _ at ext
      obtain ⟨u, hu, _⟩ := ext
      exact List.not_mem_nil hu
  · intro h
    have bad := h child keyC (by decide +kernel) rfl ⟨[], rfl⟩
    rcases bad with own | ⟨_, ext⟩
    · exact Bool.noConfusion (show false = true from own)
    · change ∃ u ∈ ([] : List (FootAccess Path')), _ at ext
      obtain ⟨u, hu, _⟩ := ext
      exact List.not_mem_nil hu

end Probe.MemberEntryCase
