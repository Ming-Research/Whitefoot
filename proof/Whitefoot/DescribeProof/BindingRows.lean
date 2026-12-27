import Whitefoot.DescribeProof.BindingSteps
import Whitefoot.OwnProofs.RowStatements
import Whitefoot.OwnProofs.RowLastBinding
import Whitefoot.ConcurrencyProof.StateAccesses

/-!
# The states a running frame can still name (part L8, #2187)

A transfer copies a prepared argument. A statement beginning at this
row holds its object through the waiting guard. A completion has no
binding event. Together with the origins of ordinary captures these
account for every new record used by a valid reference.
-/

namespace Kernel.DescribeProof.BoundStates

open ExitFacts ExitHistory Strands

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}
  {m n : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} {u : Store} {es : List RowEvent}
  {act : ActId} {name : String} {o : ObjId}

/-- A reference in an argument slot belongs to a reference parameter.
The frame invariant already tracks those slots across intervening rows. -/
theorem temp_held (reach : R.Reached m) (agreed : R.AgreedRun m)
    (run : RunningFrame R.code R.env m s st f) (j : Nat) :
    selectionHeld m.store st.holding f.act (tempName "arg" j) := by
  obtain ⟨_, live, found, _, _, rest, stack⟩ := run
  have all := agreed.agree.2 live s st found
  rw [stack] at all
  obtain ⟨⟨fn, k, b, a, point, body, state, agree⟩, _⟩ := all
  have states := (stateRootsHeld C P Ty R m s st reach live found f
    (by rw [stack]; exact List.mem_cons_self)).2 fn k b a point body state
  simp only [frameAgrees, fitsIn, Bool.and_eq_true] at agree
  intro v ts get targets
  have mem : Root.binding f.act (tempName "arg" j) ∈ m.store.activationRoots f.act :=
    List.mem_filterMap.mpr ⟨_, ov_root?_mem get, by simp⟩
  have ok := List.all_eq_true.mp agree.1.1.1.2 _ mem
  simp only [Creation.argument_name, Bool.not_true, Bool.false_or, get] at ok
  cases idx : (List.range b.params.length).find? (tempName "arg" · == tempName "arg" j) with
  | none => cases v <;> simp [idx] at ok
  | some i =>
    have same : tempName "arg" i = tempName "arg" j := by simpa using List.find?_some idx
    cases param : b.params[i]? with
    | none => cases v <;> simp [idx, param] at ok
    | some p =>
      obtain ⟨x, t, mode⟩ := p
      cases mode with
      | own =>
        cases v with
        | owned => cases targets
        | ref | range => simp [idx, param] at ok
      | ref => exact (states.2 i x t param).2 v ts (by rw [same]; exact get) targets

private theorem uses_held {v : Held} {ts : List Place} {holding : List ObjId}
    (roots : rootsOf ts v.support (stateHeld holding)) (uses : UsesState ts v.support o) :
    o ∈ holding := by
  obtain ⟨q, mem, root⟩ := uses_iff.mp uses
  have allowed : stateHeld holding q.root := (List.mem_append.mp mem).elim (roots.1 q) (roots.2 q)
  rw [root] at allowed
  exact allowed

/-- A begin leaves the strand at the guard of this very object. -/
private theorem waiting (reach : R.Reached m) (step : stepAt R.code R.env m (.strand s) = some n)
    (run : RunningFrame R.code R.env m s st f) {h : Atomic} {next : P}
    (res : R.result m st f = .ok u es (.atomicBegin o h next)) :
    n.heldAt o (.statement f.act.1) = true := by
  obtain ⟨_, live, found, owes, mode, callers, stack⟩ := run
  have own : f.act.1 = s :=
    (frame_ids reach live (List.mem_of_find?_eq_some found) f (by rw [stack]; exact List.mem_cons_self)).trans
      (ExitOthers.strand_id found)
  rw [own]
  unfold Realized.result at res
  obtain ⟨b, events, control, eq⟩ :=
    ReplaySteps.rowNextOf (step : stepBy R.code R.env m s = some n) found owes mode stack res
  subst eq
  have earlier : (ReplaySteps.rowMachine m st.id u es).strands = m.strands := by
    unfold ReplaySteps.rowMachine
    (rw [Machine.noteClaims_strands, Machine.emit_strands]) <;> rfl
  generalize ReplaySteps.rowMachine m st.id u es = z at control earlier
  simp only [applyControl] at control
  split at control
  · cases control
  split at control
  · rename_i v began
    cases control
    have same := (OwnStep.begins_strands began).trans earlier
    let nextStrand := { st with steps := st.steps + 1, mode := Mode.atomic o h [] next }
    refine HandleSteps.statement_iff.mpr ⟨nextStrand, StateOrder.set_look same found rfl, .inr ?_⟩
    change (h.held o).contains o = true
    simp [Atomic.held]
  · cases control

private theorem ordinary (d : RowWhole C P Ty) (reach : d.R.Reached d.m)
    (step : stepAt d.R.code d.R.env d.m (.strand d.strand) = some n)
    (user : ∀ j, name ≠ tempName "arg" j) {i : Nat} {ts : List Place} {b : RefSupport}
    (last : lastBind (d.m.afterRow d.st.id d.store d.events).trace (.binding d.f.act name) = some (i, ts, b))
    (mem : RowEvent.refBind (.binding d.f.act name) ts b ∈ d.events) (uses : UsesState ts b o) :
    n.heldAt o (.statement d.f.act.1) = true := by
  have acts := d.stepChecks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  have matched := acts.2
  rcases row_held d.toRowRun user mem uses with was | ⟨h, g, atEnd⟩
  · refine row_still reach step d.running d.ran ?_ was
    intro q eq
    rw [eq] at matched
    obtain ⟨_, end_⟩ := HoldingChanges.controlMatches_atomicEnd matched
    rw [(RowControl.event_silent d end_ rfl rfl).2] at mem
    cases mem
  · have only := StateLanding.alone d (Ev.mem_of_getLast? atEnd) rfl
    obtain ⟨t, wait, stored⟩ := atomic_control matched only
    have shape : ∃ hdr next, d.ctl = .atomicBegin t hdr next := by
      generalize d.ctl = ctl at wait ⊢
      cases ctl
      case atomicBegin x hdr next =>
        simp [Control.waitingBinder, only] at wait
        subst wait
        exact ⟨hdr, next, rfl⟩
      all_goals simp [Control.waitingBinder] at wait
    obtain ⟨hdr, next, ctl⟩ := shape
    rw [ExitOthers.strand_id d.running.2.2.1] at last
    obtain ⟨_, _, record, _⟩ := recordedAfter reach d.running d.ran _ _ [⟨.state t, []⟩] stored rfl
    rw [record] at last
    simp only [Option.some.injEq, Prod.mk.injEq] at last
    obtain ⟨_, rfl, rfl⟩ := last
    have same : t = o := by
      have selected := uses_iff.mp uses
      simpa [Held.support, Held.base, Held.selectors, RefSupport.places] using selected
    subst t
    have ran := d.ran
    rw [ctl] at ran
    exact waiting reach step d.running ran

/-- Every record for a name other than an argument slot. -/
theorem bound (agree : ∀ m, R.Reached m → R.AgreedRun m)
    (user : ∀ j, name ≠ tempName "arg" j) : BoundHere R act name := by
  apply bound_of_rows
  intro m n s st f u es ctl reach step _ run res eq i ts support last mem o uses
  subst act
  obtain ⟨fn, j, point, hz⟩ := realizes_at reach.1 run
  have exec := res
  unfold Realized.result at exec
  rw [exec] at hz
  obtain ⟨c, a, node, hat, acts, leaves⟩ := stepRealizes_ok hz
  have formed := nodeFormed_of_programFormed reach.1.2.1 hat
  obtain ⟨b, body, hi, hn, rfl⟩ := nodeAt?_some hat
  cases tr : node.transfers with
  | false =>
    obtain ⟨_, pass⟩ := Joins.final_pass reach.1.1 reach.1.2.1 body
    have lt := (List.getElem?_eq_some_iff.mp hn).1
    let d : RowWhole C P Ty := StepRow.whole
      { R, m, strand := s, st, f, fn, j, b, node, input := a, output := _
        store := u, events := es, ctl, runs := reach.bare, running := run, point, body
        atNode := hn, ordinary := tr, state := Realized.stateAt_of body hi
        out := Realized.outAt_of (R := R) body (pass.atNode lt).after, result := res }
    exact ordinary d reach step user last mem uses
  | true =>
    have single := SelfTransfer.singleton reach.1.2.2.2.1 body hn formed tr
    obtain ⟨_, k, v, _, get, targets, rfl⟩ := StackOrder.transfer_record acts leaves single mem
    have held := temp_held reach (agree _ reach) run k v ts get targets
    refine row_still reach step run res ?_ (uses_held (v := v) held uses)
    intro q eq
    simp only [stepActs, Bool.and_eq_true] at acts
    have matched := acts.2
    rw [eq] at matched
    obtain ⟨_, end_⟩ := HoldingChanges.controlMatches_atomicEnd matched
    rw [single] at end_
    cases end_

theorem running (agree : ∀ m, R.Reached m → R.AgreedRun m) (reach : R.Reached m)
    (run : RunningFrame R.code R.env m s st f) (own : f.act.1 = s) {v : Held}
    (get : m.store.root? (.binding f.act name) = some v) (valid : refValid m.trace (.binding f.act name) = true) :
    ∀ q ∈ v.places, stateHeld st.holding q.root := by
  by_cases arg : ∃ j, name = tempName "arg" j
  · obtain ⟨j, rfl⟩ := arg
    intro q mem
    cases ht : v.targets with
    | none =>
      cases v with
      | owned => cases mem
      | ref | range => cases ht
    | some ts =>
      have roots := temp_held reach (agree _ reach) run j v ts get ht
      simp only [Held.places, ht, Option.getD_some, List.mem_append] at mem
      exact mem.elim (roots.1 q) (roots.2 q)
  · refine state_held (recordedAt reach) ?_ get valid
    intro o used
    exact held_running reach (bound agree (fun j eq => arg ⟨j, eq⟩)) run.2.1
      (by rw [own]; exact run.2.2.1) run.2.2.2.2.1 used

end Kernel.DescribeProof.BoundStates
