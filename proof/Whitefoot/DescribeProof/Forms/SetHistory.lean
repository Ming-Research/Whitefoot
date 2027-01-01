module

public import Whitefoot.DescribeProof.Continued
public import Whitefoot.DescribeProof.Forms.ObjectEnd
public import Whitefoot.DescribeProof.Forms.Returning.ListArrived
public import Whitefoot.DescribeProof.Forms.SetTargets
public import Whitefoot.DescribeProof.Moments
public import Whitefoot.DescribeProof.Others

/-!
# What an assignment's slot holds after it made a handle (#2122)

The symbolic acts leave open what an object operation gives the result, so what
the slot holds at the assignment's phase 1 is read off the execution. The
activation arrived there by its last row, which is the assignment's own
(`sourceRow_near`) and wrote a handle to the slot (`sourceRow_makes`). Until the
row that takes it, cleanup and the steps of other strands leave the slot alone
(`handle_held`).
-/

@[expose] public section


namespace Kernel.FormsProof.SetSlot

open DescribeProof DescribeProof.Formed DescribeProof.Arrivals ReadyArrivalsProof

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {s : StrandId} {f g : Frame SourcePt} {m n n1 : Machine SourcePt}
  {prior earlier : List (Machine SourcePt)} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
  {ctl : Control SourcePt}

private theorem writes_once {dest : Place} {q : SourcePt} (h : WritesHandle dest q ctl) : GoesAtOnce ctl := by
  rcases h with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> exact True.intro

/-- The step that writes a handle leaves it at its binding and owes no release. -/
private theorem handle_left (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) n)
    (ready : Ready n s g) (running : n.strand? s = some strand) {x : String} {q : SourcePt}
    (row : execRow strand.reach (Code.rowAt (R.code src) g.point g.act) n.store [] = .ok store events ctl)
    (writes : WritesHandle (.binding g.act x) q ctl)
    (step : stepBy (R.started src start received) env n s = some n1) :
    (∃ o, n1.store.get? (.binding g.act x) = some (.owned (.handle o))) ∧
      ∀ st1, n1.strand? s = some st1 → st1.owedPlaces = [] := by
  have from_ := step_from h free reach running step
  obtain ⟨run, callers, frames⟩ := ready_running reach ready running
  have owes : ∀ st1, n1.strand? s = some st1 →
      n1.strand? s = some { strand with steps := strand.steps + 1, frames := { g with point := q } :: callers } →
      st1.owedPlaces = [] := by
    intro st1 found after
    obtain rfl := Option.some.inj (found.symm.trans after)
    exact owes_none (st := strand) run.2.2.2.1
  rcases writes with ⟨kind, walk, v, rfl⟩ | ⟨o, rfl⟩
  · obtain ⟨_, written, _, put, kept, _, after⟩ := create_leaves from_ (Realized.run_running.mpr run) frames row
    exact ⟨⟨_, (kept.get? (r := .binding g.act x) [] (by intro eq; cases kind <;> cases eq)).trans
      (StateProof.get?_put_self put)⟩, fun st1 found => owes st1 found after⟩
  · obtain ⟨put, _, after⟩ := share_leaves from_ (Realized.run_running.mpr run) frames row
    exact ⟨⟨o, StateProof.get?_put_self put⟩, fun st1 found => owes st1 found after⟩

/-- A step of another strand or of the host leaves a ready activation's
bindings alone. -/
private theorem other_keeps (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: n :: earlier))
    (ready : Ready m s f) (was : Ready n s f) (same : m.strand? s = n.strand? s) (x : String) :
    m.store.get? (.binding f.readAct x) = n.store.get? (.binding f.readAct x) := by
  obtain ⟨⟨_, step⟩, prev⟩ := execution_tail ex
  have reach := newest_reached prev
  have mine : f.readAct.1 = s := by
    rw [Others.read_ready (h.runsAt free reach).toLandsAt was]
    exact ready_own (h.runsAt free reach).toLandsAt was
  obtain ⟨owned, run⟩ := (h.runsAt free reach).owned
  obtain ⟨_, st, found, _, _, _, _, frames⟩ := was
  have busy : st.frames ≠ [] := by rw [frames]; exact List.cons_ne_nil _ _
  have kept := Others.unread_kept owned run ((h.lands free ex).edge reach step) step ready.1 found same busy
  exact kept.get? (r := .binding f.readAct x) [] mine

variable {fn : SourceFn} {s0 e : Tree} {op : ObjectOp} {as : List Tree} {q : SourcePt}

/-- At its arrival at phase 1 of an assignment that made a handle, an
activation's slot holds the handle. -/
private theorem handle_arrived (h : DescribePremises w permits src env start received) (covered : StepStaysCovered)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior) (ready : Ready m s f)
    (arrives : Reader.Arrives (m :: prior) s f) (fn_ : (R.source src).fn? f.point.fn = some fn)
    (one : f.point.phase = 1) (stands : stmtAt fn.body f.point.pos = some s0) (kind : s0.stmt.prod = "set_stmt")
    (update : updateOf (R.params src) (R.source src) (RootTypes.rowStmt fn f.point.pos s0) = none)
    (updated : targetUpdateOf? (R.params src) (R.source src) f.point.fn (RootTypes.rowStmt fn f.point.pos s0) = none)
    (right : (RootTypes.rowStmt fn f.point.pos s0).kids.find? (·.prod == "expr") = some e)
    (call : callOf (R.params src) (R.source src) e = none)
    (object : objectOf (R.params src) (R.source src) e = some (op, as)) :
    ∃ o, m.store.get? (.binding f.readAct (hiddenName "result" f.point.pos)) = some (.owned (.handle o)) := by
  have ex := so.execution
  have reached := newest_reached ex
  have caller := Others.ready_plain (h.runsAt free reached) ready
  have source : R.InSource src f.point := by
    show ((R.source src).fn? f.point.fn).isSome = true
    rw [fn_]
    rfl
  cases last : R.lastPoint src prior s f with
  | none =>
    have zero := ListStage.first_phase h covered free so ready source last
    omega
  | some p =>
  obtain ⟨made, earlier, g, left, _⟩ := last_left ex last
  obtain ⟨n1, strand, store, events, ctl, sub, step, _, running, row, goes⟩ := next_point (h.lands free ex) ex ready arrives left
  have soMade := soFar_before so left.1
  have reachMade := newest_reached soMade.execution
  have sourceG := SiteCode.has_of_ran h.contexts.sites (Others.ready_plain (h.runsAt free reachMade) left.2.1) row
  obtain ⟨strand', fnG, sG, stG, inputsG, here⟩ :=
    here_of (h.runsAt free reachMade) covered (so.before _ left.1) left.2.1 sourceG
  obtain rfl : strand' = strand := Option.some.inj (here.at_.symm.trans running)
  have mine : g.act = f.readAct := here.own.symm.trans left.2.2.1
  have writes : WritesHandle (.binding g.act (hiddenName "result" f.point.pos)) f.point ctl := by
    have own : Code.rowAt (R.code src) g.point g.act =
        sourceRowOf (R.params src) (R.source src) posInfo g.point g.act →
        WritesHandle (.binding g.act (hiddenName "result" f.point.pos)) f.point ctl := fun shape => by
      rw [shape] at row
      obtain ⟨sameFn, near⟩ := own_execRow_finishes strand'.reach (sourceRow_near here.fn_ here.caller) row _ goes
      have eq : fnG = fn := by
        rw [sameFn, here.fn_] at fn_
        exact Option.some.inj fn_
      subst eq
      have pos := near one (by simp [prodAt, stands, kind])
      have at' : stmtAt fnG.body g.point.pos = some s0 := by rw [← pos]; exact stands
      rw [pos] at update updated right ⊢
      rw [sameFn] at updated
      exact own_execRow_finishes strand'.reach
        (sourceRow_makes here.fn_ here.caller at' kind update updated right call object) row _ goes one pos
    rcases here.shape with shape | ⟨_, prep⟩ | ⟨_, shape⟩
    · exact own shape
    · obtain ⟨refs, rfl⟩ := (prep _ _).1 _ _ _ row
      rw [List.mem_singleton.1 goes] at caller
      cases caller
    · -- A counted loop's header goes on in the loop or past it, at no phase 1.
      have away : ∀ x ∈ ctl.continuations, x.phase ≠ 1 := by
        rw [shape] at row
        refine own_execRow_finishes strand'.reach (Q := fun ctl => ∀ x ∈ ctl.continuations, x.phase ≠ 1) ?_ row
        have to : ∀ x : SourcePt, x.phase ≠ 1 → ∀ y ∈ (Control.goto x).continuations, y.phase ≠ 1 :=
          fun x ok y mem => List.mem_singleton.1 mem ▸ ok
        have lit : ∀ {name : String} {pos : SPos} {ph : Nat} {c : Option SiteCaller}, ph ≠ 1 →
            (⟨name, pos, ph, c⟩ : SourcePt).phase ≠ 1 := fun ne => ne
        unfold loopHeaderRow
        split
        · exact .outside _
        · refine .read _ _ fun _ => .read _ _ fun _ => ?_
          split
          · split
            · refine readRefs_finishes _ (fun _ => ?_) _ _
              exact .finish _ (to _ (lit (by decide)))
            · exact .finish _ (to _ (lit (by decide)))
          · exact .outside _
      exact absurd one (away _ goes)
  obtain ⟨⟨o, holds⟩, owes⟩ := handle_left h free reachMade left.2.1 running row writes step
  obtain ⟨st1, g1, callers, found, mode, frames, act, cleanup⟩ :=
    runs_after (c := R.started src start received) (reached_bare reachMade) left.2.1 running row step (writes_once writes)
  have reach : ∀ {x rest}, (x :: rest) <:+ prior →
      Reaches (R.started src start received) env (Machine.start (R.started src start received)) x := fun {x rest} there =>
    newest_reached (execution_suffix (m :: prior) x rest ex (there.trans (List.suffix_cons m prior)))
  obtain ⟨st, seen, _, _, _, _, kept⟩ :=
    store_since (R := w.realized src env start received) found mode frames cleanup prior m ex (h.lands free ex).landed sub ready.1
      fun x rest before size is => left.2.2.2 x rest before (by simp only [List.length_cons] at size; omega) g1
        ((Others.read_ready (h.runsAt free (reach before)).toLandsAt is).trans (act.trans mine)) is
  have own : f.readAct.1 = s := by
    rw [Others.read_ready (h.runsAt free reached).toLandsAt ready]
    exact ready_own (h.runsAt free reached).toLandsAt ready
  obtain ⟨_, actual, there, _, pending, _⟩ := id ready
  obtain rfl : actual = st := Option.some.inj (there.symm.trans seen)
  rw [owes st1 found, owedPlaces_eq actual, pending] at kept
  rw [mine] at holds
  exact ⟨o, (kept.get? (r := .binding f.readAct (hiddenName "result" f.point.pos)) [] own).trans holds⟩

/-- At phase 1 of an assignment that made a handle, the slot holds the handle. -/
theorem handle_held (h : DescribePremises w permits src env start received) (covered : StepStaysCovered)
    (free : RaceFreeRuns (R.started src start received) env) (fn_ : (R.source src).fn? q.fn = some fn)
    (one : q.phase = 1) (stands : stmtAt fn.body q.pos = some s0) (kind : s0.stmt.prod = "set_stmt")
    (update : updateOf (R.params src) (R.source src) (RootTypes.rowStmt fn q.pos s0) = none)
    (updated : targetUpdateOf? (R.params src) (R.source src) q.fn (RootTypes.rowStmt fn q.pos s0) = none)
    (right : (RootTypes.rowStmt fn q.pos s0).kids.find? (·.prod == "expr") = some e)
    (call : callOf (R.params src) (R.source src) e = none)
    (object : objectOf (R.params src) (R.source src) e = some (op, as)) :
    ∀ (prior : List (Machine SourcePt)) (m : Machine SourcePt) (f : Frame SourcePt),
      DescribedSoFar (R := R) src env start received m prior → Ready m s f → f.point = q →
      ∃ o, m.store.get? (.binding f.readAct (hiddenName "result" q.pos)) = some (.owned (.handle o)) := by
  intro prior
  induction prior with
  | nil =>
    intro m f so ready at_
    rcases same_or_arrives so.execution ready with ⟨_, _, none_, _⟩ | launch | ⟨_, _, _, _, there⟩ | arrives
    · cases none_
    · obtain ⟨_, _, _, _, _, launched⟩ := launch
      simp [SourcePt.callAct?, Others.ready_plain (h.runsAt free (newest_reached so.execution)) ready] at launched
    · rw [Others.ready_plain (h.runsAt free (newest_reached so.execution)) ready] at there
      cases there
    · subst at_
      exact handle_arrived h covered free so ready arrives fn_ one stands kind update updated right call object
  | cons n earlier ih =>
    intro m f so ready at_
    rcases same_or_arrives so.execution ready with ⟨_, _, eq, was, same⟩ | launch | ⟨_, _, _, _, there⟩ | arrives
    · obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      obtain ⟨o, holds⟩ := ih n f (soFar_before so (List.suffix_refl _)) was at_
      exact ⟨o, (other_keeps h free so.execution ready was same _).trans holds⟩
    · obtain ⟨_, _, _, _, _, launched⟩ := launch
      simp [SourcePt.callAct?, Others.ready_plain (h.runsAt free (newest_reached so.execution)) ready] at launched
    · rw [Others.ready_plain (h.runsAt free (newest_reached so.execution)) ready] at there
      cases there
    · subst at_
      exact handle_arrived h covered free so ready arrives fn_ one stands kind update updated right call object

end Kernel.FormsProof.SetSlot
