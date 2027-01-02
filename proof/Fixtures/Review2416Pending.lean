import Whitefoot.ExchangeOrigin

namespace Review2416Pending

open Kernel Kernel.ExchangeOrigin

variable {σ : StateSetting} {s : Site σ} {mid : ArrivalAt σ} {out : SValuation → Prop}

/-- Without a record of this cut, a write through a reference that is not valid under some
admitted valuation starts no run, whichever constructor the run uses. -/
theorem missing {st : State σ} {act : Act σ} {a b : ArrivalAt σ} {prior res : SValuation → Prop} {rest : List (Act σ)}
    (ended : ¬ Ordinary st a prior act)
    (none_ : ∀ s : Site σ, st = s.written → act = s.last → ¬ Nonempty (Pending s a prior)) :
    ¬ ActsTaken σ st (act :: rest) a b prior res := by
  have no : ∀ {b : ArrivalAt σ}, ¬ Permit st act a b prior := by
    intro b permit
    rcases permit.pending with valid | ⟨s, cut, last, pending, _⟩
    · exact ended valid
    · exact none_ s cut last pending
  intro run
  cases run with
  | @cons _ _ _ _ _ _ _ _ permit _ _ => exact no permit
  | @known _ _ _ _ _ _ _ _ _ _ permit _ _ _ => exact no permit

/-- A record is of one store and one placement: an arrival that the first write did not
make has none. -/
theorem other_store (diff : s.atReads.store.put s.p (some (.owned s.y)) ≠ some mid.store) :
    ¬ Nonempty (Pending s mid out) := fun ⟨p⟩ => diff p.put

theorem other_placement (diff : mid.place ≠ s.atReads.place) : ¬ Nonempty (Pending s mid out) :=
  fun ⟨p⟩ => diff p.placed

/-- The two writes put each old value in the other place, and the reference was valid when
both places were read. -/
theorem crossed {last b : ArrivalAt σ} {res : SValuation → Prop} (p : Pending s mid out)
    (run : ActsTaken σ s.written [s.last] mid last out res) {w : SValuation} (hw : res w)
    {st : State σ} {v : SValuation} (write : SecondWrite s st v mid b) :
    s.atReads.store.put s.p (some (.owned s.y)) = some mid.store ∧
    mid.store.put s.q (some (.owned s.x)) = some b.store ∧
    historyAfter st mid b s.q (some (.owned s.x)) (.write s.q) = true ∧
    ∃ v, p.afterRight v ∧ referenceValid s.read s.atReads v s.ref = true := by
  obtain ⟨u, _, _, _, input, _, captured, _⟩ := p.transitions run hw
  exact ⟨p.put, write.put, write.history, u, input, captured.valid⟩

theorem overwritten {b : ArrivalAt σ} {st : State σ} {v : SValuation}
    (changed : contentIn (evalAll σ v st) (st.canon (s.name ++ " operand 0")) ≠ some (.owned s.x)) :
    ¬ SecondWrite s st v mid b :=
  fun write => changed write.saved.1.symm

/-- The second write cannot restore the history of a holder that the first write ended. -/
theorem stale_history {b : ArrivalAt σ} {st : State σ} {v : SValuation} (write : SecondWrite s st v mid b)
    {r : String × String} (mem : r ∈ st.roots) {q : Place} (place : mid.place r.1 = some q) (away : q ≠ s.q)
    {h : Held} (held : mid.store.get? q = some h) (refers : h.targets.isNone = false)
    (live : σ.refValid s.atReads.history q.root = true)
    (ended : σ.refValid mid.history q.root = false) : b.history ≠ s.atReads.history := by
  have dead := write.ended mem place away held refers ended
  intro stale
  rw [stale, live] at dead
  cases dead

/-! ## The versions the first write saves -/

/-- An arrival that saved nothing says nothing of an ended reference. -/
theorem nothing_saved {st : State σ} {a : ArrivalAt σ} {v : SValuation} {ref : String} (none_ : a.saved = none) :
    ¬ SavedTarget st a v ref := by
  rintro ⟨⟨_, _, _, saved, _⟩, _⟩
  rw [none_] at saved
  cases saved

/-- Nor does it offer a start to a write through a temporary: such a write asks what an
ordinary use asks. -/
theorem nothing_offered {st : State σ} {a : ArrivalAt σ} {v : SValuation} {ref : String} (none_ : a.saved = none)
    (write : WriteResolves σ st v a ref) : TemporaryResolves σ st v a ref := (writeResolves_iff none_).1 write

/-- A write saves a version only where a root of its state holds it, validly before the
write. -/
theorem saved_was_valid {st : State σ} {a b : ArrivalAt σ} {p : Place} {h : Option Held} {x : String}
    {xs rs : List String} (after : markKept st a b p h = true) (saved : b.saved = some (xs, rs)) (mem : x ∈ xs) :
    ∃ r q, (r, x) ∈ st.roots ∧ a.place r = some q ∧ σ.refValid a.history q.root = true := by
  unfold markKept at after
  rw [saved] at after
  obtain ⟨_, each⟩ := Bool.and_eq_true_iff.1 after
  obtain ⟨⟨r, ver⟩, root, held⟩ := List.any_eq_true.1 (List.all_eq_true.1 each x mem)
  unfold sparedBinding at held
  simp only [Bool.and_eq_true, beq_iff_eq, Option.any_eq_true] at held
  obtain ⟨same, _, q, place, valid, _⟩ := held
  subst same
  exact ⟨r, q, root, place, valid⟩

/-- Nothing is saved past the second write. -/
theorem nothing_left {b : ArrivalAt σ} {st : State σ} {v w : SValuation} {ref : String} {T : State σ}
    (write : SecondWrite s st v mid b) : ¬ SavedTarget T b w ref := nothing_saved write.unmarked

#print axioms missing
#print axioms other_store
#print axioms other_placement
#print axioms crossed
#print axioms overwritten
#print axioms stale_history
#print axioms saved_was_valid
#print axioms nothing_offered
#print axioms nothing_left
#print axioms SecondWrite.of_written
#print axioms pending_of_steps
#print axioms Pending.prefix_run
#print axioms Pending.finish
#print axioms Pending.pair_run

end Review2416Pending
