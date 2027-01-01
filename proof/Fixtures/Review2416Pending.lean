import Whitefoot.ExchangeOrigin

namespace Review2416Pending

open Kernel Kernel.ExchangeOrigin

variable {σ : StateSetting} {s : Site σ} {mid : ArrivalAt σ} {out : SValuation → Prop}
  (p : ExchangeOrigin.Pending s mid out) (b : ArrivalAt σ)

theorem finish (step : Prepare p.cut (.finish s) b (fun _ => True)) :
    Runs p.cut [.finish s] (.plain (p.cut.st.perform s.last) b (From p.cut (.finish s) b)) :=
  Runs.taken_one (.finish s p b _) rfl step

theorem finish_known (x : String) (h : Held) (value : (p.cut.st.perform s.last).isVal x = true)
    (step : Prepare p.cut (.finish s) b (fun v => contentIn (evalAll σ v (p.cut.st.perform s.last)) x = some h)) :
    Runs p.cut [.finish s] (.plain (p.cut.st.perform s.last) b (Known p.cut (.finish s) b x h)) :=
  .known x h (.finish s p b _) rfl value step (.nil _)

/-- This excludes both constructors for every output predicate, even
when the input still supplies every batch needed by the local step. -/
theorem missing (st : State σ) (a : ArrivalAt σ) (prior : SValuation → Prop)
    (last : Cut σ) (rest : List (Instruction σ)) :
    ¬ Runs (.plain st a prior) (.finish s :: rest) last := by
  intro run
  obtain ⟨_, advance, _⟩ := run.head
  exact ordinary_rejected s st a prior s.last advance.matches.1

theorem strip (last : Cut σ) (run : Runs p.cut [.finish s] last) (v : SValuation) :
    Prepare p.cut (.finish s) last.arrival (fun _ => True) ∧
    ¬ Runs (.plain p.cut.st mid out) [.finish s] last ∧
    ¬ Runs (.plain p.cut.st mid (fun w => w = v)) [.finish s] last :=
  ⟨run.prepare_one, missing _ _ _ _ _, missing _ _ _ _ _⟩

theorem no_intervening (act : Act σ) (rest : List (Instruction σ)) (last : Cut σ) :
    ¬ Runs p.cut (.act act :: rest) last := by
  intro run
  obtain ⟨_, advance, _⟩ := run.head
  have impossible : some s = none := advance.expected
  cases impossible

theorem different_site (other : Site σ) (diff : s ≠ other) (last : Cut σ) :
    ¬ Runs p.cut [.finish other] last := by
  intro run
  obtain ⟨_, advance, _⟩ := run.head
  exact diff (Option.some.inj (show some s = some other from advance.expected))

theorem no_reuse (last : Cut σ) : ¬ Runs p.cut [.finish s, .finish s] last := by
  intro run
  obtain ⟨cut, first, tail⟩ := run.head
  obtain ⟨_, second, _⟩ := tail.head
  have bad := second.matches.1
  rw [first.matches.2] at bad
  exact ordinary_rejected s cut.st cut.arrival cut.admits s.last bad

theorem ordinary_iff (st : State σ) (a : ArrivalAt σ) (prior : SValuation → Prop) (acts : List (Act σ)) :
    ActsTaken σ st acts a b prior out ↔
      Runs (.plain st a prior) (acts.map Instruction.act) (.plain (st.applyAll acts) b out) :=
  ⟨Runs.ordinary, fun run => run.forget⟩

theorem crossed (last : Cut σ) (run : Runs p.cut [.finish s] last) {w : SValuation} (hw : last.admits w) :
    s.atReads.store.put s.p (some (.owned s.y)) = some mid.store ∧
    mid.store.put s.q (some (.owned s.x)) = some last.arrival.store ∧
    historyAfter p.cut.st mid last.arrival s.q (some (.owned s.x)) (.write s.q) = true ∧
    ∃ v, p.afterRight v ∧ referenceValid s.read s.atReads v s.ref = true := by
  obtain ⟨v, _, _, _, input, _, captured, _, _, _, _, _, _, write, _⟩ := p.transitions run hw
  exact ⟨p.put, write.put, write.history, v, input, captured.valid⟩

theorem wrong_target (other : Site σ) (diff : s.q ≠ other.q) (last : Cut σ) :
    ¬ Runs p.cut [.finish other] last :=
  different_site p other (fun h => diff (congrArg Site.q h)) last

theorem wrong_first_write (other : Site σ) (diff : s.put ≠ other.put) (last : Cut σ) :
    ¬ Runs p.cut [.finish other] last :=
  different_site p other (fun h => diff (congrArg Site.put h)) last

/-- With current validity the very same edit is an ordinary step.
Without it the pending record does not grant an ordinary access. -/
theorem ordinary_boundary {st : State σ} {v : SValuation}
    (write : SecondWrite s st v mid b) :
    ActTaken σ st v mid b s.last ↔ referenceValid st mid v s.ref = true := by
  refine ⟨?_, write.ordinary⟩
  rintro ⟨_, _, _, _, _, _, valid, _⟩
  exact valid

theorem stripped_at (last : Cut σ) {v : SValuation} (input : out v)
    (cover : CoversUnder σ p.cut.st mid v)
    (ended : ∀ batch : List (String × Option Held), (∀ n ∈ p.cut.st.nodes, batch.lookup n.name = none) →
      referenceValid p.cut.st mid (v.supply batch) s.ref = false) :
    ¬ ActsTaken.At (.plain p.cut.st mid out) [s.last] last := by
  intro run
  obtain ⟨batch, fresh, step, _⟩ := (Runs.ordinary run.plain_one).prepare_one v input cover
  have ordinary : ActTaken σ p.cut.st (v.supply batch) mid last.arrival s.last := step
  obtain ⟨_, _, _, _, _, _, valid, _⟩ := ordinary
  exact Bool.noConfusion ((ended batch fresh).symm.trans valid)

/-- Splitting at the actual intermediate arrival cannot let the finish
restore the pre-write history of the holder of entries. -/
theorem stale_history (last : Cut σ) {action : Act σ} (run : ActsTaken.At p.cut [action] last)
    {w : SValuation} (hw : last.admits w) {r : String × String} (mem : r ∈ p.cut.st.roots)
    {q : Place} (place : mid.place r.1 = some q) (away : q ≠ s.q)
    {h : Held} (held : mid.store.get? q = some h) (refers : h.targets.isNone = false)
    (live : σ.refValid s.atReads.history q.root = true)
    (ended : σ.refValid mid.history q.root = false) :
    action = s.last ∧ last.origin = .ordinary ∧ last.arrival.history ≠ s.atReads.history := by
  obtain ⟨eq, finish, clear⟩ := run.pending_one
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, write, _⟩ := p.transitions finish hw
  have dead := write.ended mem place away held refers ended
  refine ⟨eq, clear, ?_⟩
  intro stale
  rw [stale, live] at dead
  cases dead

theorem overwritten {st : State σ} {v : SValuation}
    (changed : contentIn (evalAll σ v st) (st.canon (s.name ++ " operand 0")) ≠ some (.owned s.x)) :
    ¬ SecondWrite s st v mid b :=
  fun write => changed write.saved.1.symm

/-- Even equal old values and equal addresses cannot license a finish
from a different placement or a different position in the row. -/
theorem wrong_placement (other : Site σ)
    (diff : s.atReads.place ≠ other.atReads.place) (last : Cut σ) :
    ¬ Runs p.cut [.finish other] last :=
  different_site p other (fun h => diff (congrArg (fun site : Site σ => site.atReads.place) h)) last

theorem wrong_prefix (other : Site σ) (diff : s.records ≠ other.records) (last : Cut σ) :
    ¬ Runs p.cut [.finish other] last :=
  different_site p other (fun h => diff (congrArg Site.records h)) last

#print axioms wrong_placement
#print axioms wrong_prefix
#print axioms ActsTaken.At.exchange
#print axioms stale_history
#print axioms overwritten
#print axioms stripped_at
#print axioms ActsTaken.At.split
#print axioms ActsTaken.At.append
#print axioms ActsTaken.At.pending
#print axioms ordinary_boundary
#print axioms SecondWrite.of_written
#print axioms Pending.take
#print axioms wrong_target
#print axioms wrong_first_write
#print axioms pending_of_steps
#print axioms Site.erased
#print axioms Pending.complete
#print axioms ordinary_iff
#print axioms crossed
#print axioms finish
#print axioms finish_known
#print axioms strip
#print axioms no_intervening
#print axioms different_site
#print axioms no_reuse
#print axioms Pending.prefix_run
#print axioms Runs.ordinary
#print axioms Runs.split
#print axioms Runs.append

end Review2416Pending
