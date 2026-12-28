import Whitefoot.DescribeProof.AfterReturn
import Whitefoot.DescribeProof.Forms.Carrying
import Whitefoot.DescribeProof.ResultDeclaration
import Whitefoot.DescribeProof.SitePlaces

/-!
# A call whose result the next row takes (part L8, #2187)

The machine writes one slot. The symbolic edge leaves the result in
the call's own node. Even when temporary bindings leave before the next
row, the valuation there still gives that node the value written.
-/

namespace Kernel.DescribeProof

open FormsProof StateProof _root_.Kernel.DescribeProof.Formed

variable {σ : StateSetting} {pt : SourcePt} {act : ActId} {prm : RowParams}
  {sp : SourceStateParams σ} {source : Source} {c : SrcCode σ} {row : Row SourcePt} {a : ArrivalAt σ}

private theorem early_result {st : State σ} {v : SValuation} {h : Held}
    (phase : pt.phase = 1)
    (slot : a.store.get? (.binding act (hiddenName "result" pt.pos)) = some h)
    (value : contentIn (evalAll σ v st) (st.canon s!"{pt.pos}.0 result") = some h) :
    slotsAgree σ st v a act (hiddenSlots prm sp source c row pt act) = true := by
  rw [SitePlaces.early_slots (show pt.phase < 4 ∨ 5 ≤ pt.phase ∧ pt.phase ≤ 7 by omega)]
  cases row <;> first | rfl | split
  all_goals simp [slotsAgree, slot, value, sameHeld_self]

theorem return_slots (laws : StateLaws σ) {st : State σ} {info : CallInfo σ}
    (wf : st.WellFormed = true) (formed : info.formedIn st = true)
    (phase : pt.phase = 1) (name : info.result = s!"{pt.pos}.0 result")
    {result : RootEntry σ.toRelSetting} (typed : ResultEntry σ info result)
    {rs : List Owned} (returned : result.held = .owned (packResults rs))
    {store : Store} (size : rs.length = 1)
    (puts : StepShares.Puts store
      ([Place.binding act (hiddenName "result" pt.pos)].zip (rs.map Held.owned)) a.store)
    {a1 a2 b : ArrivalAt σ} {args out : SValuation → Prop} {after : List (Act σ)}
    (made : (callContinuation σ st info).actsFormed after = true) (all : AllLeave after)
    (taken : ActsTaken σ (callContinuation σ st info) after a2 b (FromCall st info a1 a2 result.held args) out)
    {v : SValuation} (admitted : out v) :
    slotsAgree σ ((callContinuation σ st info).applyAll after).readMeasures v a act
      (hiddenSlots prm sp source c row pt act) = true := by
  apply early_result (h := result.held) phase
  · obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp size
    obtain ⟨u, _, put, rest⟩ := puts
    change a.store = u at rest
    rw [rest, returned]
    exact get?_put_self put
  · obtain ⟨w, from_, keeps, _⟩ := leaves_back taken all v admitted
    have initial := (Extend.callContinuation_wf laws (Extend.wellFormed_iff.1 wf) formed).2
    have more := Grows.acts laws initial.wellFormed made
    rw [← name]
    exact (more.trans (Grows.measures laws more.two)).holds keeps
      (ResultDeclaration.result_value laws wf formed typed from_).1

end Kernel.DescribeProof
