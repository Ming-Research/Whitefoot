module

public import Whitefoot.OwnProofs.RecordlessRuns
public import Whitefoot.ConcurrencyProof.ReplaySteps

/-!
# The steps of a realized run, row and control

`ReplaySteps.rowRaw` and its forms split a strand's step into its row and the
control it goes on with, at the machine the row's window record leaves. A
realized run holds no such record, so there the control runs at the row's own
machine and strand.
-/

@[expose] public section


namespace Kernel.SeqRun

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {K : Machine P → Prop}
  {x x' n : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} {fs : List (Frame P)}

theorem ReachedWith.running (reach : R.ReachedWith K x) {e : List Effect}
    (raw : stepStrand R.code R.env x s = .next n e) (look : x.strand? s = some st) (empty : st.pending = [])
    (mode : st.mode = .run) (frames : st.frames = f :: fs) {store : Store} {evs : List RowEvent} {ctl : Control P}
    (row : execRow st.reach (Code.rowAt R.code f.point f.act) x.store [] = .ok store evs ctl) :
    R.Running x s st f :=
  ⟨⟨reach.2.2.1, reach.2.2.1.busy_row row, reach.2.2.1.calm (stepStrand_next_shape raw).2.2⟩,
    (stepStrand_next_shape raw).1, look, empty, mode, fs, frames⟩

/-- The frame a strand of a realized run takes a step at is in no call of a
supplied window operation. -/
theorem ReachedWith.unapplied (reach : R.ReachedWith K x) {e : List Effect}
    (raw : stepStrand R.code R.env x s = .next n e) (look : x.strand? s = some st) (empty : st.pending = [])
    (mode : st.mode = .run) (frames : st.frames = f :: fs) {store : Store} {evs : List RowEvent} {ctl : Control P}
    (row : execRow st.reach (Code.rowAt R.code f.point f.act) x.store [] = .ok store evs ctl) :
    appliesNoWindow R.code f fs = true := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rows, _⟩ := reach.1
  exact (rows x (.inr ⟨trivial, rfl⟩)).unapplied (reach.running raw look empty mode frames row) frames

/-- `ReplaySteps.rowRaw` in a realized run. -/
theorem ReachedWith.rowRaw (reach : R.ReachedWith K x) {e : List Effect}
    (raw : stepStrand R.code R.env x s = .next n e) (look : x.strand? s = some st) (empty : st.pending = [])
    (mode : st.mode = .run) (frames : st.frames = f :: fs) :
    ∃ store evs ctl, execRow st.reach (Code.rowAt R.code f.point f.act) x.store [] = .ok store evs ctl ∧
      applyControl R.env (ReplaySteps.rowMachine x st.id store evs) { st with steps := st.steps + 1 } f fs ctl
        (RowEvent.accesses evs) (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) =
        .next n e := by
  obtain ⟨store, evs, ctl, row, control⟩ := ReplaySteps.rowRaw raw look empty mode frames
  rw [Machine.afterStampedRow_eq] at control
  exact ⟨store, evs, ctl, row, reach.plain (reach.running raw look empty mode frames row) frames control⟩

/-- `ReplaySteps.rowNext` in a realized run. -/
theorem ReachedWith.rowNext (reach : R.ReachedWith K x) (step : stepBy R.code R.env x s = some x')
    (look : x.strand? s = some st) (empty : st.pending = []) (mode : st.mode = .run)
    (frames : st.frames = f :: fs) :
    ∃ store evs ctl m₂ e, execRow st.reach (Code.rowAt R.code f.point f.act) x.store [] = .ok store evs ctl ∧
      applyControl R.env (ReplaySteps.rowMachine x st.id store evs) { st with steps := st.steps + 1 } f fs ctl
        (RowEvent.accesses evs) (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) =
        .next m₂ e ∧ x' = commit m₂ e := by
  obtain ⟨n, e, raw⟩ := stepBy_next step
  obtain ⟨store, evs, ctl, row, control⟩ := reach.rowRaw raw look empty mode frames
  exact ⟨store, evs, ctl, n, e, row, control, ReplaySteps.commitOf step raw⟩

/-- `ReplaySteps.rowNextOf` in a realized run. -/
theorem ReachedWith.rowNextOf (reach : R.ReachedWith K x) {store : Store} {evs : List RowEvent} {ctl : Control P}
    (step : stepBy R.code R.env x s = some x') (look : x.strand? s = some st) (empty : st.pending = [])
    (mode : st.mode = .run) (frames : st.frames = f :: fs)
    (row : execRow st.reach (Code.rowAt R.code f.point f.act) x.store [] = .ok store evs ctl) :
    ∃ m₂ e, applyControl R.env (ReplaySteps.rowMachine x st.id store evs) { st with steps := st.steps + 1 } f fs ctl
        (RowEvent.accesses evs) (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) =
        .next m₂ e ∧ x' = commit m₂ e := by
  obtain ⟨store', evs', ctl', m₂, e, row', control, done⟩ := reach.rowNext step look empty mode frames
  rw [row] at row'
  injection row' with h1 h2 h3
  subst h1 h2 h3
  exact ⟨m₂, e, control, done⟩

end Kernel.SeqRun
