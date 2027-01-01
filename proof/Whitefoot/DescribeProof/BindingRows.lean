module

public import Whitefoot.DescribeProof.BindingSteps
public import Whitefoot.OwnProofs.RowStatements
public import Whitefoot.OwnProofs.RowLastBinding
public import Whitefoot.ConcurrencyProof.StateAccesses

/-!
# The states a running frame can still name (part L8, #2187)

A statement beginning at this
row holds its object through the waiting guard. A completion has no
binding event. Together with the origins of ordinary captures these
account for every new record used by a valid reference.
-/

@[expose] public section


namespace Kernel.DescribeProof.BoundStates

open ExitFacts ExitHistory Strands

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}
  {m n : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} {u : Store} {es : List RowEvent}
  {act : ActId} {name : String} {o : ObjId}

/-- A begin leaves the strand at the guard of the statement's objects. -/
private theorem waiting (reach : R.run.Reached m) (step : stepAt R.code R.env m (.strand s) = some n)
    (run : R.run.Running m s st f) {h : Atomic} {next : P}
    {t : ObjId} (res : R.result m st f = .ok u es (.atomicBegin t h next)) (held : o ∈ h.held t) :
    n.heldAt o (.statement f.act.1) = true := by
  obtain ⟨_, live, found, owes, mode, callers, stack⟩ := run
  have own : f.act.1 = s :=
    (frame_ids reach live (List.mem_of_find?_eq_some found) f (by rw [stack]; exact List.mem_cons_self)).trans
      (ExitOthers.strand_id found)
  rw [own]
  unfold Realized.result at res
  obtain ⟨b, events, control, eq⟩ :=
    ReplaySteps.rowNextOfPlain (step : stepBy R.code R.env m s = some n) found owes mode stack res rfl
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
    let nextStrand := { st with steps := st.steps + 1, mode := Mode.atomic t h [] next }
    refine HandleSteps.statement_iff.mpr ⟨nextStrand, StateOrder.set_look same found rfl, .inr ?_⟩
    change (h.held t).contains o = true
    exact List.contains_iff_mem.mpr held
  · cases control

private theorem ordinary (d : RowWhole C P Ty) (eq : d.R = R.run) (reach : d.R.Reached d.m)
    (step : stepAt d.R.code d.R.env d.m (.strand d.strand) = some n)
    {i : Nat} {ts : List Place} {b : RefSupport}
    (last : lastBind (d.m.afterRow d.st.id d.store d.events).trace (.binding d.f.act name) = some (i, ts, b))
    (mem : RowEvent.refBind (.binding d.f.act name) ts b ∈ d.events) (uses : UsesState ts b o) :
    n.heldAt o (.statement d.f.act.1) = true := by
  have run := d.running
  have res := d.ran
  have reached := reach
  rw [eq] at run res reached step
  have acts := d.stepChecks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  have matched := acts.2
  rcases row_held d.toRowRun mem uses with was | ⟨x, h, g, atEnd, begun⟩
  · refine row_still reached step run res ?_ was
    intro q eq
    rw [eq] at matched
    obtain ⟨_, end_⟩ := HoldingChanges.controlMatches_atomicEnd matched
    rw [(RowControl.event_silent d end_ rfl rfl).2] at mem
    cases mem
  · have only := StateLanding.alone d (Ev.mem_of_getLast? atEnd) rfl
    obtain ⟨⟨t, hdr, next, ctl⟩, _⟩ := RowBegins.control_waits matched only
    obtain ⟨i', held, stored⟩ := (StateLanding.begun_names d atEnd ctl).each name begun
    rw [ExitOthers.strand_id d.running.2.2.1] at last
    obtain ⟨_, _, record, _⟩ := recordedAfter reach d.running d.ran _ _ [⟨.state i', []⟩] stored rfl
    rw [record] at last
    simp only [Option.some.injEq, Prod.mk.injEq] at last
    obtain ⟨_, rfl, rfl⟩ := last
    have same : i' = o := by
      have selected := uses_iff.mp uses
      simpa [Held.support, Held.base, Held.selectors, RefSupport.places] using selected
    subst same
    rw [ctl] at res
    exact waiting reached step run res held

/-- Every binding recorded by a row or a new activation. -/
theorem bound : BoundHere R act name := by
  apply bound_of_rows
  intro m n s st f u es ctl reach step _ run res eq i ts support last mem o uses
  subst act
  rcases running_cases reach.1 run with ⟨fn, j, point, hz⟩ | library
  rotate_left
  · exact (library.noBinds res mem).elim
  have exec : R.run.result m st f = .ok u es ctl := res
  unfold Realized.result at exec
  rw [exec] at hz
  obtain ⟨c, a, node, hat, _, _⟩ := stepRealizes_ok hz
  obtain ⟨b, body, hi, hn, rfl⟩ := nodeAt?_some hat
  obtain ⟨_, pass⟩ := Joins.final_pass reach.1.1 reach.1.2.1 body
  have lt := (List.getElem?_eq_some_iff.mp hn).1
  let d : RowWhole C P Ty := StepRow.whole
    { R := R.run, m, strand := s, st, f, fn, j, b, node, input := a, output := _
      store := u, events := es, ctl, runs := reach.bare, running := run, point, body
      atNode := hn, state := Realized.stateAt_of body hi
      out := SeqRun.outAt_of (R := R.run) body (pass.atNode lt).after, result := res }
  exact ordinary (R := R) d rfl reach step last mem uses

theorem running (reach : R.run.Reached m)
    (run : R.run.Running m s st f) (own : f.act.1 = s) {v : Held}
    (get : m.store.root? (.binding f.act name) = some v) (valid : refValid m.trace (.binding f.act name) = true) :
    ∀ q ∈ v.places, stateHeld st.holding q.root := by
  refine state_held (recordedAt reach) ?_ get valid
  intro o used
  exact held_running reach bound run.2.1 (by rw [own]; exact run.2.2.1) run.2.2.2.2.1 used

end Kernel.DescribeProof.BoundStates
