import Fixtures.AppendBirth

namespace Probe.MemberEntryCase
open Kernel Probe.Concurrency Probe.JoinHandleProof

def ordered := go (program false) takeAll.inOrder []
def serialLaunch := ordered (ordered (Machine.start (program false)))
def afterA := ordered (ordered serialLaunch)

theorem orderedEntry :
    Reaches (program false) takeAll.inOrder (Machine.start (program false)) afterA ∧
    afterA.originOf [] = b ∧ afterA.store.get? len = some (.owned (OwnFixture.u 1)) ∧
    afterA.store.get? w = some (.owned (OwnFixture.storage 1 1 0 [some item])) := by
  refine ⟨?_, by decide +kernel⟩
  exact .step _ (ordered (Machine.start (program false))) _ (.strand []) (rootStep (by decide +kernel))
    (.step _ serialLaunch _ (.strand []) (rootStep (by decide +kernel))
      (.step _ (ordered serialLaunch) _ (.strand []) (rootStep (by decide +kernel))
        (.step _ afterA _ (.strand []) (rootStep (by decide +kernel)) (.refl _))))

theorem wroteEarly : Wrote (written false) b b ∧ Wrote (aloneWrite false) b b := by
  unfold Wrote
  decide +kernel

/-- Actual and solo steps agree on the event and destination. The first
member is still at its first row when the second writes. -/
theorem early :
    (born false).store.get? len = some (.owned (OwnFixture.u 0)) ∧
    (born false).store.get? x = some (.owned (u8 0)) ∧
    stepBy (program false) takeAll (born false) b = some (written false) ∧
    stepBy (program false) takeAll.solo (born false) b = some (aloneWrite false) ∧
    StepsAlone (program false) takeAll.solo b (fun _ => True) (born false) (aloneWrite false) ∧
    (Wrote (written false) b b ∧ Wrote (aloneWrite false) b b) ∧
    ((written false).strand? [0]).map (·.completed) = some false ∧
    (written false).store.get? len = some (.owned (OwnFixture.u 0)) :=
  ⟨by decide +kernel, by decide +kernel, go_ok (by decide +kernel), go_ok (by decide +kernel),
    .step _ (aloneWrite false) _ trivial (go_ok (by decide +kernel)) (.refl _),
    wroteEarly, by decide +kernel⟩

end Probe.MemberEntryCase
