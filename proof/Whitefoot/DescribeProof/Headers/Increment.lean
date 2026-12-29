import Whitefoot.DescribeProof.Headers.Count
import Whitefoot.DescribeProof.Headers.Further
import Whitefoot.DescribeProof.ClauseReads.HeaderReads

/-!
# The counter at two visits (part L8, #2265)

The back edge has a value for the counter. Its checked sum therefore has
both operands, and the operand named at the header still holds the value
it had at the last visit.
-/

namespace Kernel.DescribeProof.Headers

open StateProof StateProof.Growing StateProof.HeaderBinder FormsProof

variable {σ : StateSetting} {E S : State σ} {h : HeaderInfo} {nexts : List (State σ)} {b : Counted}
  {derives : State σ → Obligation → Bool} {prev a : ArrivalAt σ} {u v : SValuation}

theorem counter_value (laws : StateLaws σ) (wfE : E.WellFormed = true) (formed : h.formedIn E nexts = true)
    (counted : h.counted = some b) (covers : CoversUnder σ (header σ derives E h) prev u)
    {p : Place} (place : prev.place b.root = some p) :
    prev.store.get? p = contentIn (evalAll σ u (header σ derives E h)) b.value ∧
      (header σ derives E h).has b.value = true := by
  obtain ⟨_, _, _, _, _, ok⟩ := countedOk_of laws formed counted
  have shape := ClauseReads.counter_shape laws derives wfE formed counted ok
  have values := (Extend.headerValues_wf laws derives (Extend.wellFormed_iff.1 wfE) (Extend.headerOk_of formed)).2
  have quiet := FormsProof.header_quiet laws derives values
  have wf := (Extend.header_wf laws derives values).2.wellFormed
  have name : (header σ derives E h).names.lookup b.name = some b.root := by
    rw [quiet.names, shape.name]
  obtain ⟨q, at_, same, _⟩ := plain_agrees covers (formal?_of_name name) ((quiet.rootVer b.root).trans shape.root)
  obtain rfl := Option.some.inj (place.symm.trans at_)
  have node := quiet.adds.nodes _ shape.node
  obtain ⟨n, mem, named, _⟩ := wf_value wf node
  exact ⟨same.trans (node_content wf u node), named ▸ has_of_mem mem⟩

theorem CountStep.stores {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    {bound : List (String × Owned)} (step : CountStep E S h b) (reading : StateReading src prm sp bound)
    (laws : StateLaws σ) (wfE : E.WellFormed = true) (wfS : S.WellFormed = true)
    (formed : h.formedIn E nexts = true) (next : S ∈ nexts) (counted : h.counted = some b) (own : b.next = b.root)
    (before : CoversUnder σ (header σ derives E h) prev u) (now : CoversUnder σ S a v)
    (sub : ∀ n ∈ (header σ derives E h).readMeasures.nodes, n ∈ S.nodes)
    (keeps : KeepsInputs (header σ derives E h).readMeasures u v)
    (live : RootLive σ S a b.next false) {p : Place} (place : prev.place b.root = some p)
    (place' : a.place b.root = some p) :
    ∃ t : IntTy, ∃ z, prev.store.get? p = some (.owned (t.val z)) ∧
      a.store.get? p = some (.owned (t.val (z + 1))) ∧
      contentIn (evalAll σ v S) b.value = some (.owned (t.val z)) := by
  obtain ⟨_, _, _, _, _, ok⟩ := countedOk_of laws formed counted
  obtain ⟨plain, ver, root, _⟩ := ok.next _ next
  obtain ⟨q, result, there, has, _⟩ := live
  obtain ⟨q', there', same, _⟩ := plain_agrees now plain root
  rw [own] at there there' root
  have eq : q = p := Option.some.inj (there.symm.trans place')
  have eq' : q' = p := Option.some.inj (there'.symm.trans place')
  subst q q'
  obtain ⟨t, z, operand, sum⟩ := step.increment reading wfS v root (same.symm.trans has)
  obtain ⟨old, named⟩ := counter_value laws wfE formed counted before place
  have values := (Extend.headerValues_wf laws derives (Extend.wellFormed_iff.1 wfE) (Extend.headerOk_of formed)).2
  have wf := (Extend.header_wf laws derives values).2.wellFormed
  have more := StateProof.measuresCover laws wf
  have wfQ := (header_made laws derives wfE formed).wf
  have nodes := more.2.1.1.1
  refine ⟨t, z, ?_, has.trans (congrArg some sum), operand⟩
  rw [content_carried wf wfS (fun n mem => sub n (nodes n mem))
    (Identities.keeps_down wf wfQ nodes keeps) named] at operand
  exact old.trans operand

end Kernel.DescribeProof.Headers
