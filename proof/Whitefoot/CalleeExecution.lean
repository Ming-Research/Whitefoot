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
