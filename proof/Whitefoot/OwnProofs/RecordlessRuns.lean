module

public import Whitefoot.OwnProofs.Interface
public import Whitefoot.Unrecorded

/-!
# A realized run holds no window record

Realization puts no running row in a call of a supplied window operation
(`appliesNoWindow`), so no return and no scope's end of the run changes a
window its callers wait on. The machines of the run then hold no window record
(`SeqRun.ReachedOver.unrecorded`), and each of its rows steps as its accesses
followed by its control (`SeqRun.StepFrom.control`). What a caller's references
keep across a supplied window operation is no part of these proofs: it is owed
where such an operation is linked to a node (#2379).
-/

@[expose] public section


namespace Kernel.SeqRun

variable {C P Ty : Type} [Code C P] {R : SeqRun C P Ty} {m m' : Machine P} {s : StrandId}

omit [Code C P] in
theorem Shift.unrecorded (sh : R.Shift m s m') (bare : m.unrecorded = m) : m'.unrecorded = m' := by
  have base : sh.base.unrecorded = sh.base := by
    have shifts := sh.shifts
    generalize sh.base = b at shifts
    generalize sh.origin = o at shifts
    cases shifts with
    | turn => exact bare
    | note pt =>
      exact congrArg (fun x : Machine P =>
        (x.setCounts sh.f.origin { x.counts sh.f.origin with sites := (x.counts sh.f.origin).sites + 1 }).noteLaunch
          sh.f.origin (x.counts sh.f.origin).sites pt) bare
    | begins entry site i args =>
      refine Machine.emit_holds_none ?_ s (StepCongr.Plain.binds _ _)
      exact congrArg (fun x : Machine P => (inOrderMembers x sh.f.origin site i [(entry, args)]).1) bare
    | retires =>
      refine congrArg (fun x : Machine P => x.dropActivation (sh.f.origin, 0))
        (Machine.emit_holds_none bare s fun k mem => ?_)
      obtain ⟨_, rfl⟩ := activationEnd_scope mem
      rfl
  have own : ∀ y : Strand P, y.windows = sh.st.windows → y.unrecorded = y := fun y same =>
    Strand.unrecorded_of_bare (same.trans (Machine.bare_strand bare sh.found))
  rw [sh.after, Machine.unrecorded_setStrand, base]
  refine congrArg (fun y : Strand P => sh.base.setStrand y) ?_
  apply own
  rfl

variable [DecidableEq Ty]

/-- The row a running frame of a machine whose rows realize the program runs
is in no call of a supplied window operation. -/
theorem rowsRealizeAt.unapplied (rows : R.rowsRealizeAt m) {st : Strand P} {f : Frame P} {rest : List (Frame P)}
    (running : R.Running m s st f) (frames : st.frames = f :: rest) : appliesNoWindow R.code f rest = true := by
  obtain ⟨_, _, _, _, _, named, _⟩ := rows s st f running
  rw [frames] at named
  exact named

/-- A machine the run reaches holds no window record. -/
theorem ReachedOver.unrecorded {now : Prop} {K : Machine P → Prop} (h : R.ReachedOver now K m) :
    m.unrecorded = m := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rows, _⟩ := h.1
  refine h.2.2.1.invariant_past (on := R.rowsRealizeAt) (fun m => m.unrecorded = m)
    (Machine.start_unrecorded R.code) ?_ (fun u old => rows u (.inl old))
  intro m m' src here on _ bare goes
  cases here.steps goes with
  | shift sh => exact sh.unrecorded bare
  | honest step =>
    cases src with
    | strand s =>
      refine stepBy_holds_none bare (fun st live found pending mode f rest frames => ?_) step
      have still := here.still step found pending mode frames
      exact (on here).unapplied ⟨⟨here, still⟩, live, found, pending, mode, rest, frames⟩ frames
    | host s => exact stepAt_holds_none bare (fun _ same => by cases same) step
    | terminate => exact stepAt_holds_none bare (fun _ same => by cases same) step

/-- The control of a running frame's row, as `rowStep` applies it at a machine
the run reaches, is applied right after the row's own events. -/
theorem ReachedWith.plain {K : Machine P → Prop} (reach : R.ReachedWith K m) {st : Strand P} {f : Frame P}
    {callers : List (Frame P)} (run : R.Running m s st f) (frames : st.frames = f :: callers) {x : Strand P}
    {id : StrandId} {store : Store} {evs : List RowEvent} {ctl : Control P} {accs : List Access}
    {eff : List Effect} {r : StrandStep P}
    (step : applyControl R.env ((({ m with store } : Machine P).emit id
        ((rowStamp R.code m store x f callers ctl).kinds evs)).noteClaims (RowEvent.accesses evs))
      (windowStrand x callers ctl (windowBoundary R.code m.store store x f callers ctl)) f callers ctl accs eff = r)
    (same : x.windows = st.windows := by rfl) :
    applyControl R.env ((({ m with store } : Machine P).emit id (evs.map RowEvent.toEvKind)).noteClaims
      (RowEvent.accesses evs)) x f callers ctl accs eff = r := by
  have bare := ReachedOver.unrecorded reach
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rows, _⟩ := reach.1
  have named := (rows m (.inr ⟨trivial, rfl⟩)).unapplied run frames
  have own : x.windows = [] := same.trans (Machine.bare_strand bare run.2.2.1)
  rw [rowStamp_unapplied R.code (Machine.bare_members bare) store own named ctl,
    windowBoundary_unapplied R.code m.store store own named ctl, WindowStamp.kinds_none, windowStrand_none] at step
  exact step

/-- A successful step with a defined row commits the result of its control,
after the row's writes and its recorded events. -/
theorem StepFrom.control {st : Strand P} {f : Frame P} {rest : List (Frame P)} {store : Store}
    {evs : List RowEvent} {ctl : Control P} (h : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hs : st.frames = f :: rest) (hr : R.result m st f = .ok store evs ctl) :
    ∃ n e, applyControl R.env (m.afterRow st.id store evs) { st with steps := st.steps + 1 } f rest
      ctl (RowEvent.accesses evs) (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared)
        = .next n e ∧ m' = commit n e := by
  have bare := ReachedOver.unrecorded h.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rows, _⟩ := h.1.1
  obtain ⟨reach, _, hst, hstep, _⟩ := h
  have still := reach.2.2.1.still hstep hst hp hm hs
  obtain ⟨n, e, hss⟩ := stepBy_next hstep
  refine ⟨n, e, ?_, ?_⟩
  · obtain ⟨hend, ⟨st', hst', hc⟩, hx⟩ := stepStrand_next_shape hss
    rw [hst] at hst'
    cases hst'
    have named := (rows m (.inr ⟨trivial, rfl⟩)).unapplied
      ⟨⟨reach.2.2.1, still⟩, hend, hst, hp, hm, rest, hs⟩ hs
    rw [stepStrand_row hend hst hc hx hp hm] at hss
    have plain := rowStep_unapplied R.code R.env (Machine.bare_members bare)
      (st := { st with steps := st.steps + 1 }) (Machine.bare_strand (st := st) bare hst) named hs hr
    exact plain.symm.trans hss
  · unfold stepBy at hstep
    simp only [hss] at hstep
    split at hstep
    · exact (Option.some.inj hstep).symm
    · cases hstep

end Kernel.SeqRun
