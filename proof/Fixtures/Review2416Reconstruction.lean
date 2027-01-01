import Whitefoot.DescribeProof.Expressions.ExchangeFinish
import Whitefoot.ExchangeDestination
import Whitefoot.StateProof.Follows
import Whitefoot.DescribeProof.Forms.Held

namespace Review2416Reconstruction

open Kernel Kernel.FormsProof Kernel.DescribeProof Kernel.StateProof

/-- A run of an ordinary act can be rebuilt from one covered input, even when the original
run carried a known output. The rebuilt run keeps the act and both arrivals, and forgets the
extra output constraint. -/
theorem singleton_input {σ : StateSetting} {st : State σ} {act : Act σ}
    {a b : ArrivalAt σ} {prior out : SValuation → Prop} {v : SValuation}
    (run : ActsTaken σ st [act] a b prior out) (ordinary : ExchangeOrigin.Ordinary st a prior act) (input : prior v)
    (cover : CoversUnder σ st a v) :
    ActsTaken σ st [act] a b (fun w => w = v) (FromAct st act a b (fun w => w = v)) := by
  obtain ⟨batch, fresh, step⟩ := prepare_one run v input cover
  refine taken_one (fun w same _ => ?_) (.ordinary ?_)
  · subst w
    exact ⟨batch, fresh, step⟩
  · cases act with
    | through =>
      intro w same _
      subst w
      exact ordinary v input cover
    | _ => trivial

/-- Even a correct destination and a typed saved value cannot reconstruct
the ordinary write when the holder has ended. -/
theorem ended_destination {σ : StateSetting} {s : ExchangeOrigin.Site σ}
    {st : State σ} {a : ArrivalAt σ} {v : SValuation}
    (resolved : ExchangeOrigin.Destination st a v s.ref s.right.path s.q)
    (typed : ValueTyped st v (s.name ++ " operand 0"))
    (ended : referenceValid st a v s.ref = false) : ¬ WriteStands st v a s.last := by
  intro stands
  have valid := (ExchangeOrigin.Destination.write_stands (s := s) resolved typed).mp stands
  rw [ended] at valid
  cases valid

/-- Even with a pending first write and an address returning the right place, a rejected
slot rules out the second write, however the run may take it. -/
theorem wrong_slot {σ : StateSetting} {e : ExchangeOrigin.Site σ}
    {mid last : ArrivalAt σ} {out res : SValuation → Prop} {v : SValuation} (input : out v)
    (cover : CoversUnder σ e.written mid v) {t : RefTarget}
    (one : (e.written.targetsOf e.written.nodes.length e.ref).filter
      (RefTarget.selected v (evalAll σ v e.written)) = [t])
    (other : (t.capture == .plain) = false) {path : Path}
    (address : rangeAddress σ e.written v (e.written.rangeSource t.root (t.capture.source (e.written.canon e.ref)))
      (t.capture.below ++ e.right.path.canonical e.written.canon) = some (e.q, path))
    (bad : slotBacked ((e.written.rootVer t.root).bind (contentValue (evalAll σ v e.written)))
      mid.store e.q path = false) : ¬ ActsTaken σ e.written [e.last] mid last out res := by
  intro run
  obtain ⟨batch, fresh, step⟩ := prepare_one run v input cover
  obtain ⟨target, p, _, _, _, only, _, found, _⟩ := step
  rw [evalAll_supply v e.written batch fresh] at only
  obtain rfl : t = target := (List.cons.inj (one.symm.trans only)).1
  rw [throughPlace_supply fresh] at found
  rcases StateProof.Writes.throughPlace_backed found with ⟨plain, _⟩ | ⟨_, _, q, at_, backed⟩
  · rw [other] at plain
    cases plain
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (address.symm.trans at_))
    rw [bad] at backed
    cases backed

#print axioms Kernel.DescribeProof.exchange_wrote
#print axioms Kernel.DescribeProof.exchange_root_places
#print axioms Kernel.DescribeProof.exchange_edit_storage
#print axioms Kernel.DescribeProof.exchange_same
#print axioms wrong_slot
#print axioms Kernel.DescribeProof.exchange_table
#print axioms Kernel.DescribeProof.exchange_backed
#print axioms Kernel.DescribeProof.exchange_other_version_at
#print axioms Kernel.DescribeProof.exchange_selected
#print axioms Kernel.DescribeProof.exchange_same_version
#print axioms Kernel.DescribeProof.exchange_moved_target
#print axioms Kernel.DescribeProof.exchange_temporary_resolves
#print axioms Kernel.DescribeProof.exchange_resolved
#print axioms Kernel.DescribeProof.exchange_marked
#print axioms Kernel.DescribeProof.saved_target_of_holder
#print axioms Kernel.DescribeProof.exchange_storage_paths
#print axioms Kernel.DescribeProof.exchange_write
#print axioms Kernel.DescribeProof.selected_path_type
#print axioms Kernel.DescribeProof.exchange_target_type
#print axioms Kernel.DescribeProof.exchange_records
#print axioms Kernel.DescribeProof.exchange_read
#print axioms Kernel.DescribeProof.exchange_saved
#print axioms Kernel.DescribeProof.exchange_finish
#print axioms Kernel.ExchangeOrigin.Resolved.written
#print axioms singleton_input
#print axioms ended_destination
#print axioms Kernel.ExchangeOrigin.Pending.destination
#print axioms Kernel.ExchangeOrigin.Destination.ordinary
#print axioms Kernel.ExchangeOrigin.Destination.write_stands

end Review2416Reconstruction
