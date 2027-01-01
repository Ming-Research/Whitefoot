import Whitefoot.DescribeProof.Expressions.ExchangeFinish
import Whitefoot.ExchangeDestination
import Whitefoot.StateProof.Follows
import Whitefoot.DescribeProof.Forms.Held

namespace Review2416Reconstruction

open Kernel Kernel.FormsProof

/-- The original singleton interface admits reconstruction from any
covered input, even when the original run carried a known output.
The reconstructed run keeps the action and both arrivals, but only
requires the singleton input and forgets the extra output constraint. -/
theorem singleton_input {σ : StateSetting} {st : State σ} {act : Act σ}
    {a b : ArrivalAt σ} {prior out : SValuation → Prop} {v : SValuation}
    (run : ActsTaken σ st [act] a b prior out) (input : prior v) (cover : CoversUnder σ st a v) :
    ActsTaken σ st [act] a b (fun w => w = v) (FromAct st act a b (fun w => w = v)) := by
  obtain ⟨batch, fresh, step⟩ := prepare_one run v input cover
  apply taken_one
  intro w same _
  subst w
  exact ⟨batch, fresh, step⟩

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

/-- Even with a pending first write and an address returning the
right place, a rejected slot rules out both forms of the second step. -/
theorem wrong_slot {σ : StateSetting} {e : ExchangeOrigin.Site σ}
    {mid : ArrivalAt σ} {out : SValuation → Prop} {last : ExchangeOrigin.Cut σ}
    (p : ExchangeOrigin.Pending e mid out) {v : SValuation} (input : out v)
    (cover : CoversUnder σ p.cut.st mid v) {t : RefTarget}
    (one : (p.cut.st.targetsOf p.cut.st.nodes.length e.ref).filter
      (RefTarget.selected v (evalAll σ v p.cut.st)) = [t])
    (other : (t.capture == .plain) = false) {path : Path}
    (address : rangeAddress σ p.cut.st v (p.cut.st.rangeSource t.root (t.capture.source (p.cut.st.canon e.ref)))
      (t.capture.below ++ e.right.path.canonical p.cut.st.canon) = some (e.q, path))
    (bad : slotBacked ((p.cut.st.rootVer t.root).bind (contentValue (evalAll σ v p.cut.st)))
      mid.store e.q path = false) : ¬ ActsTaken.At p.cut [e.last] last := by
  intro run
  rcases DescribeProof.exchange_finish_address p run input cover one with
    ⟨plain, _⟩ | ⟨_, _, q, found, backed⟩
  · rw [other] at plain
    cases plain
  · cases (Prod.mk.inj (Option.some.inj (address.symm.trans found))).2
    rw [bad] at backed
    cases backed

/-- Either execution constructor supplies an output satisfying the exact
postcondition, even when an ordinary step at this cut is impossible. -/
theorem covered_finish {σ : StateSetting} {s : ExchangeOrigin.Site σ}
    {mid : ArrivalAt σ} {out : SValuation → Prop} {last : ExchangeOrigin.Cut σ}
    (p : ExchangeOrigin.Pending s mid out) (laws : StateLaws σ)
    (wf : p.cut.st.WellFormed = true) (formed : s.last.formedIn p.cut.st = true)
    (run : ActsTaken.At p.cut [s.last] last) {v : SValuation} (input : out v)
    (cover : CoversUnder σ p.cut.st mid v) :
    ∃ u, last.admits u ∧ CoversUnder σ last.st last.arrival u ∧ KeepsInputs p.cut.st v u := by
  obtain ⟨u, admitted, after, kept, _⟩ := StateProof.finish_input laws wf formed run.pending_one.2.1 input cover
  refine ⟨u, admitted, ?_, kept⟩
  rw [run.state]
  exact after

/-- No choice of the split can discard the origin or change the
valuation predicate at the join of the two pieces. -/
theorem covered_prefix {σ : StateSetting} {st : State σ} {xs ys : List (Act σ)}
    {a b : ArrivalAt σ} {prior out : SValuation → Prop}
    (laws : StateLaws σ) (wf : st.WellFormed = true) (formed : st.actsFormed (xs ++ ys) = true)
    (run : ActsTaken.Edge σ st (xs ++ ys) a b prior out)
    (input : ∃ v, prior v ∧ CoversUnder σ st a v) :
    ∃ mid : ExchangeOrigin.Cut σ,
      ActsTaken.At (.plain st a prior) xs mid ∧
      ActsTaken.At mid ys (.plain (st.applyAll (xs ++ ys)) b out) ∧
      mid.st = st.applyAll xs ∧ mid.arrival.entry = a.entry ∧
      ∃ v, mid.admits v ∧ CoversUnder σ mid.st mid.arrival v := by
  obtain ⟨mid, first, tail⟩ := ActsTaken.At.split xs run
  rw [actsFormed_append, Bool.and_eq_true] at formed
  obtain ⟨_, covered, entry, _⟩ := cuts_covered laws first wf formed.1 input
  exact ⟨mid, first, tail, first.state, entry, covered⟩

theorem versions_finish {σ : StateSetting} {s : ExchangeOrigin.Site σ}
    {mid : ArrivalAt σ} {out : SValuation → Prop} {last : ExchangeOrigin.Cut σ}
    (p : ExchangeOrigin.Pending s mid out) (laws : StateLaws σ)
    (wf : p.cut.st.WellFormed = true) (formed : s.last.formedIn p.cut.st = true)
    (apart : StateProof.FollowsProof.Beside p.cut.st mid)
    (run : ActsTaken.At p.cut [s.last] last)
    (before : ∀ z, out z → CoversUnder σ p.cut.st mid z → versionsFollow σ p.cut.st z mid = true)
    {u : SValuation} (input : last.admits u) (cover : CoversUnder σ last.st last.arrival u) :
    versionsFollow σ last.st u last.arrival = true := by
  rw [run.state] at cover ⊢
  exact StateProof.FollowsProof.follows_finish p laws wf formed apart run.pending_one.2.1 before input cover

theorem finish_interface {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} (writes : WritesTake R src env start m prior) :
    FinishWrites R src m prior := writes.finish

/-- The tagged result of the write can be spliced at its input cut.
The suffix starts at the plain output, with no second permission. -/
theorem finish_suffix {σ : StateSetting} {s : ExchangeOrigin.Site σ} {mid out}
    (p : ExchangeOrigin.Pending s mid out) {a b : ExchangeOrigin.Cut σ} {xs : List (Act σ)}
    (prefixRun : ActsTaken.At a xs p.cut) (finish : ExchangeOrigin.Runs p.cut [.finish s] b) :
    ActsTaken.At a (xs ++ [s.last]) b ∧ b.origin = .ordinary := by
  have last : ActsTaken.At p.cut [s.last] b := ⟨[.finish s], rfl, finish⟩
  exact ⟨prefixRun.append last, last.pending_one.2.2⟩

#print axioms Kernel.DescribeProof.exchange_wrote
#print axioms Kernel.DescribeProof.exchange_root_places
#print axioms Kernel.DescribeProof.exchange_storage
#print axioms Kernel.DescribeProof.exchange_same
#print axioms Kernel.DescribeProof.exchange_finish_address
#print axioms wrong_slot
#print axioms Kernel.DescribeProof.exchange_table
#print axioms Kernel.DescribeProof.exchange_backed
#print axioms Kernel.DescribeProof.exchange_other_version_at
#print axioms Kernel.DescribeProof.exchange_selected
#print axioms Kernel.DescribeProof.exchange_same_version
#print axioms Kernel.DescribeProof.exchange_moved_target
#print axioms Kernel.DescribeProof.exchange_temporary_resolves
#print axioms Kernel.DescribeProof.exchange_resolved
#print axioms Kernel.DescribeProof.exchange_storage_paths
#print axioms Kernel.DescribeProof.exchange_write
#print axioms Kernel.DescribeProof.selected_path_type
#print axioms Kernel.DescribeProof.exchange_target_type
#print axioms Kernel.ActsTaken.Edge.append
#print axioms Kernel.ActsTaken.Edge.exchange_walks
#print axioms Kernel.DescribeProof.exchange_records
#print axioms Kernel.DescribeProof.exchange_read
#print axioms Kernel.DescribeProof.exchange_saved
#print axioms Kernel.DescribeProof.exchange_finish
#print axioms finish_interface
#print axioms finish_suffix
#print axioms Kernel.ExchangeOrigin.Resolved.written
#print axioms covered_prefix
#print axioms versions_finish
#print axioms covered_finish
#print axioms StateProof.finish_input
#print axioms singleton_input
#print axioms ended_destination
#print axioms Kernel.ExchangeOrigin.Pending.destination
#print axioms Kernel.ExchangeOrigin.Destination.ordinary
#print axioms Kernel.ExchangeOrigin.Destination.write_stands

end Review2416Reconstruction
