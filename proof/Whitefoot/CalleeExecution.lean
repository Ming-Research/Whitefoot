import Whitefoot.CalleeSteps

/-! # A called body's current or saved row

The member list used to classify earlier rows is that of the machine
where the frame is selected. A later launch cannot reclassify an earlier
activation. No access or race premise is needed. -/

namespace Kernel.CalleeRows

variable {ms : Ledger} {c : Started SiteCode} {ty : SourceTyping} {env : Env}
  {m n start : Machine SourcePt} {initial now : Table} {who : StrandId → Prop}
  {f : Frame SourcePt} {s y : StrandId} {a : ActId} {b : Begun}

/-- The stack at each saved row can be read against the same list as
the current stack. -/
structure Tracked (ms : Ledger) (c : Started SiteCode) (y : StrandId) (a : ActId)
    (m : Machine SourcePt) (now : Table) : Prop where
  ready : Ready ms c m
  rows : Future ms m → ∀ s b, now s = some b → Ran c y a b ∧ Aligned ms c b.machine

theorem Inputs.tracked (i : Inputs c ty) :
    Tracked ms c y a (Machine.start c) (fun _ => none) :=
  ⟨i.ready, by intro _ _ _ bad; cases bad⟩

theorem Tracked.follow (old : Tracked ms c y a start initial) (i : Inputs c ty)
    (path : FollowedRuns c env (Machine.beginning? y a) who start initial m now) :
    Tracked ms c y a m now := by
  induction path with
  | refl => exact old
  | host src _ _ step ih =>
    exact ⟨ih.ready.step i step, fun later => ih.rows (later.back ih.ready.1 step)⟩
  | @step u v t z _ _ step ih =>
    have move : stepAt c env u (.strand z) = some v := step
    refine ⟨ih.ready.step i move, ?_⟩
    intro later x b hit
    have earlier := later.back ih.ready.1 move
    unfold stillExecuting at hit
    split at hit
    · cases row : u.beginning? y a z with
      | none => rw [row] at hit; exact ih.rows earlier z b hit
      | some w =>
        rw [row] at hit
        obtain rfl := Option.some.inj (show some w = some b from hit)
        refine ⟨ran step row, ?_⟩
        obtain ⟨_, _, _, rfl⟩ := beginning_iff.mp row
        exact ih.ready.2 earlier
    · exact ih.rows earlier x b hit

/-- The actual source row, its executing strand, reading activation,
and the machine that supplies every value offset at that position. -/
def Executed (c : Started SiteCode) (y : StrandId) (a : ActId) (b : Begun) : Prop :=
  ∃ h st fs store evs ctl,
    rowFrame? b.machine (.strand b.strand) = some h ∧
    b.machine.rowOf y b.strand a h = true ∧ b.point = h.point ∧ h.readAct = a ∧
    b.machine.strand? b.strand = some st ∧ st.completed = false ∧ st.frames = h :: fs ∧
    execRow st.reach (Code.rowAt c h.point h.act) b.machine.store [] = .ok store evs ctl ∧
    ∀ r, b.offset y a (.value r b.point.pos) = countIn b.machine.store h r

theorem Tracked.executed (track : Tracked m.members c y f.act m now)
    (called : m.CalledBy y s f) (step : stepBy c env m s = some n)
    (hit : (m.beginning? y f.act s).or (now s) = some b) : Executed c y f.act b := by
  have here := track.ready.2 (Future.refl m)
  have body := (here.called.mp called).2.2
  have both : Ran c y f.act b ∧ Aligned m.members c b.machine := by
    cases row : m.beginning? y f.act s with
    | none => rw [row] at hit; exact track.rows (Future.refl m) s b hit
    | some w =>
      rw [row] at hit
      obtain rfl := Option.some.inj (show some w = some b from hit)
      refine ⟨ran step row, ?_⟩
      obtain ⟨_, _, _, rfl⟩ := beginning_iff.mp row
      exact here
  obtain ⟨⟨h, st, fs, store, evs, ctl, head, row, point, look, live, frames, exec⟩, aligned⟩ := both
  exact ⟨h, st, fs, store, evs, ctl, head, row, point, aligned.read look live frames row body,
    look, live, frames, exec, offset head⟩

theorem Inputs.run (i : Inputs c ty)
    (path : FollowedRuns c env (Machine.beginning? y f.act) (fun _ => True)
      (Machine.start c) (fun _ => none) m now)
    (called : m.CalledBy y s f) (step : stepBy c env m s = some n)
    (hit : (m.beginning? y f.act s).or (now s) = some b) : Executed c y f.act b :=
  (i.tracked.follow i path).executed called step hit

theorem Inputs.alone (i : Inputs c ty)
    (pre : FollowedRuns c env (Machine.beginning? y f.act) (fun _ => True)
      (Machine.start c) (fun _ => none) start initial)
    (path : FollowedRuns c env.solo (Machine.beginning? y f.act) (· = s) start initial m now)
    (called : m.CalledBy y s f) (step : stepBy c env.solo m s = some n)
    (hit : (m.beginning? y f.act s).or (now s) = some b) : Executed c y f.act b :=
  ((i.tracked.follow i pre).follow i path).executed called step hit

#print axioms Aligned.called
#print axioms Inputs.run
#print axioms Inputs.alone

end Kernel.CalleeRows

namespace Kernel.CalleeRows

variable {c : Started SiteCode} {env : Env} {m n start : Machine SourcePt}
  {initial now : Table} {who : StrandId → Prop} {s y : StrandId} {a : ActId} {b : Begun}

/-- Recover the actual step that scheduled the work. In isolation it may
belong to the ordinary prefix, before the change of environment. -/
theorem Saved.origin (h : Saved c env y a who start initial m s (some b)) :
    (∃ z, initial z = some b) ∨ ∃ after, stepBy c env b.machine b.strand = some after := by
  generalize eq : some b = v at h
  induction h with
  | initialAt z => exact .inl ⟨z, eq.symm⟩
  | beginAt _ _ step _ row _ =>
    cases eq
    obtain ⟨_, _, _, rfl⟩ := beginning_iff.mp row
    exact .inr ⟨_, step⟩
  | delay _ _ _ _ _ ih | other _ _ _ _ _ ih | host _ _ _ ih => exact ih eq

theorem Executed.control (row : Executed c y a b) (step : stepBy c env b.machine b.strand = some n) :
    ∃ h st fs store evs ctl u eff,
      rowFrame? b.machine (.strand b.strand) = some h ∧ b.point = h.point ∧ h.readAct = a ∧
      b.machine.strand? b.strand = some st ∧ st.frames = h :: fs ∧
      execRow st.reach (Code.rowAt c h.point h.act) b.machine.store [] = .ok store evs ctl ∧
      applyControl env (ReplaySteps.rowMachine b.machine st.id store evs)
        { st with steps := st.steps + 1 } h fs ctl (RowEvent.accesses evs)
        (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) = .next u eff ∧
      n = commit u eff := by
  obtain ⟨h, st, fs, t, events, ctl, head, _, point, read, look, _, frames, run, _⟩ := row
  refine ⟨h, st, fs, t, events, ctl, ?_⟩
  have ready := head
  simp only [rowFrame?, look, Option.bind_some] at ready
  split at ready <;> try contradiction
  rename_i empty mode
  obtain ⟨u, e, action, last⟩ := ReplaySteps.rowNextOf step look empty mode frames run
  exact ⟨u, e, head, point, read, look, frames, run, action, last⟩

/-- An activation can be present before its first row. In that case the
table supplies no statement. An access is never needed to select a case. -/
inductive AtStep (c : Started SiteCode) (env : Env) (m : Machine SourcePt) (y s : StrandId)
    (a : ActId) (now : Table) : Prop where
  | current (q : SourcePt) (own : m.ownRow? y s a = some q)
      (row : Executed c y a ⟨q, m, s⟩)
  | delayed (b : Begun) (noRow : m.ownRow? y s a = none) (kept : now s = some b)
      (row : Executed c y a b)
      (source : ∃ after, stepBy c env b.machine b.strand = some after ∨
        stepBy c env.solo b.machine b.strand = some after)
  | absent (noRow : m.ownRow? y s a = none) (empty : now s = none)

private theorem atStep
    (exec : ∀ b, (m.beginning? y a s).or (now s) = some b → Executed c y a b)
    (origin : ∀ b, now s = some b → ∃ after, stepBy c env b.machine b.strand = some after ∨
      stepBy c env.solo b.machine b.strand = some after) : AtStep c env m y s a now := by
  cases own : m.ownRow? y s a with
  | some q => exact .current q own (exec _ (by simp [Machine.beginning?, own]))
  | none =>
    cases kept : now s with
    | none => exact .absent own kept
    | some v =>
      exact .delayed v own kept (exec _ (by simp [Machine.beginning?, own, kept])) (origin v kept)

theorem originFromStart (path : FollowedRuns c env (Machine.beginning? y a) (fun _ => True)
    (Machine.start c) (fun _ => none) m now) (hit : now s = some b) :
    ∃ after, stepBy c env b.machine b.strand = some after := by
  have h := saved path s
  rw [hit] at h
  exact h.origin.resolve_left (by simp)

section Composition

variable {R : Reader} {w : Witness R} {src : SourceProgram}
  {entry : EntryStart} {received : entry.Formed} {f : Frame SourcePt}
  (rows : RowPremises w src env entry received)
  (accepts : sourceRejections (R.code src).base.params (R.code src).base.source (R.typing src) = [])
  (formed : SitesFormed (R.code src))

include rows accepts formed

theorem runAt (path : FollowedRuns (R.started src entry received) env
    (Machine.beginning? y f.act) (fun _ => True) (Machine.start (R.started src entry received))
    (fun _ => none) m now) (called : m.CalledBy y s f)
    (step : stepBy (R.started src entry received) env m s = some n) :
    AtStep (R.started src entry received) env m y s f.act now := by
  refine atStep (fun _ hit => (inputs rows accepts formed).run path called step hit) ?_
  intro v hit
  obtain ⟨after, move⟩ := originFromStart path hit
  exact ⟨after, .inl move⟩

theorem aloneAt (pre : FollowedRuns (R.started src entry received) env
    (Machine.beginning? y f.act) (fun _ => True) (Machine.start (R.started src entry received))
    (fun _ => none) start initial)
    (path : FollowedRuns (R.started src entry received) env.solo
      (Machine.beginning? y f.act) (· = s) start initial m now)
    (called : m.CalledBy y s f) (step : stepBy (R.started src entry received) env.solo m s = some n) :
    AtStep (R.started src entry received) env m y s f.act now := by
  refine atStep (fun _ hit => (inputs rows accepts formed).alone pre path called step hit) ?_
  intro v hit
  have h := saved path s
  rw [hit] at h
  rcases h.origin with ⟨z, prior⟩ | ⟨after, move⟩
  · obtain ⟨after, move⟩ := originFromStart pre prior
    exact ⟨after, .inl move⟩
  · exact ⟨after, .inr move⟩

end Composition

#print axioms Executed.control
#print axioms runAt
#print axioms aloneAt

end Kernel.CalleeRows
