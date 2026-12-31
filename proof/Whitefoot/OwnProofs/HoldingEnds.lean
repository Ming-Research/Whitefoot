module

public import Whitefoot.ConcurrencyProof.ReplaySteps
public import Whitefoot.OwnProofs.ConsumeKeeps
public import Whitefoot.OwnProofs.HostCalls
public import Whitefoot.OwnProofs.OtherRoots
public import Whitefoot.OwnProofs.WholeRuns
public import Whitefoot.ConcurrencyProof.FrameStep
public import Whitefoot.ConcurrencyProof.OwnStep
public import Whitefoot.OwnProofs.RecordlessRows

/-!
# A strand lets go of an object only where an atomic statement completes (#2011)

A strand holds the object of its atomic statement from the effect of the
statement to its completion. So where a strand held an object before a step and
no strand holds it after, the step is the row that completes the statement, and
the store after it is the one its row leaves (`ends_at`) [SHARE-2].
-/

@[expose] public section


namespace Kernel
namespace HoldingEnds

open ExitFacts Strands StrandLocal

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m m₂ m' : Machine P} {s : StrandId}
  {e : List Effect} {o : ObjId}

omit [Code C P] [DecidableEq Ty] in
/-- A strand replaced by one that holds the same holds it still. -/
theorem kept {xs : List (Strand P)} {st X : Strand P} (mem : st ∈ xs) (id : X.id = st.id) (same : X.holding = st.holding)
    (held : o ∈ st.holding) : ∃ y ∈ setL xs X, o ∈ y.holding :=
  ⟨X, List.mem_map.mpr ⟨st, mem, by simp [id]⟩, by rw [same]; exact held⟩

omit [Code C P] [DecidableEq Ty] in
theorem goto_same (st : Strand P) (p : P) : (st.goto p).id = st.id ∧ (st.goto p).holding = st.holding := by
  unfold Strand.goto
  split <;> exact ⟨rfl, rfl⟩

/-- Where the step of a strand leaves an object it held held by none, the strand
ran the row that completes its atomic statement. -/
theorem ends_step (reach : R.run.Reached m) (hss : stepStrand R.code R.env m s = .next m₂ e) {st : Strand P}
    (hs : m.strand? s = some st) (held : o ∈ st.holding) (free : ∀ y ∈ m₂.strands, o ∉ y.holding) :
    ∃ f store evs n, RunningFrame R.code R.env m s st f ∧
      execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] = .ok store evs (.atomicEnd n) ∧
      m₂.store = store := by
  obtain ⟨hend, ⟨st', hs', hcomp⟩, hexh⟩ := stepStrand_next_shape hss
  obtain rfl := Option.some.inj (hs.symm.trans hs')
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have shapes := (reached_inv1 reach.1 reach.2.2.1).1
  have shape := shapes.2.2 st mem
  have never : ∀ {X : Strand P}, m₂.strands = setL m.strands X → X.id = st.id → X.holding = st.holding → False := by
    intro X same id holding
    obtain ⟨y, hy, there⟩ := kept mem id holding held
    exact free y (same ▸ hy) there
  cases hp : st.pending with
  | cons p rest =>
    rw [stepStrand_pending hend hs hcomp hexh hp] at hss
    rcases ReplaySteps.pending_strands hss with ⟨_, _, _, same⟩ | ⟨_, _, same⟩
    · exact (never same rfl rfl).elim
    · exact (never same rfl rfl).elim
  | nil =>
    rcases shape.mode with hmode | ⟨g, rest, ids, next, hfr, hmode, hjoin⟩ |
        ⟨g, rest, o', hd, seen, next, hfr, hmode, hh0, hwait⟩ | ⟨g, rest, k, dest, writes, produced, hfr, hmode⟩
    · cases hfr : st.frames with
      | nil =>
        rw [stepStrand_row hend hs hcomp hexh hp hmode] at hss
        unfold rowStep at hss
        simp [hfr] at hss
      | cons f callers =>
        have running : RunningFrame R.code R.env m s st f :=
          ⟨Realized.run_at.mp reach.2.2.1, hend, hs, hp, hmode, callers, hfr⟩
        obtain ⟨store, evs, ctl, hex, hss⟩ := reach.rowRaw hss hs hp hmode hfr
        have res : R.result m st f = .ok store evs ctl := hex
        obtain ⟨fn, j, b, node, rf⟩ := Hold.row_facts reach (Realized.run_running.mpr running) res
        have never : ∀ {X : Strand P}, m₂.strands = setL (ReplaySteps.rowMachine m st.id store evs).strands X →
            X.id = st.id → X.holding = st.holding → False := by
          intro X same
          rw [ReplaySteps.rowMachine_strands] at same
          exact never same
        have always : m₂.strands = (ReplaySteps.rowMachine m st.id store evs).strands → False := by
          intro same
          rw [ReplaySteps.rowMachine_strands] at same
          exact free st (same ▸ mem) held
        cases ctl with
        | atomicEnd n =>
          exact ⟨f, store, evs, n, running, hex, (ControlSame.atomicEnd_store hss).trans (ReplaySteps.rowMachine_store ..)⟩
        | goto n => exact (never (goto_strands hss) rfl rfl).elim
        | scopeExit es rs n =>
          obtain ⟨_, same⟩ := scopeExit_strands hss
          exact (never same rfl rfl).elim
        | join n => exact (never (join_strands hss) rfl rfl).elim
        | joinOne dest n =>
          obtain ⟨_, _, _, _, _, same⟩ := joinOne_strands hss
          exact (never same rfl rfl).elim
        | atomicBegin o' hd n => exact (never (ctlAtomicBegin_strands hss).2 rfl rfl).elim
        | call entry args dests resume => exact (never (call_strands hss) rfl rfl).elim
        | start entry args dest n walk =>
          obtain ⟨S, same, _⟩ := start_strands hss
          rw [ReplaySteps.rowMachine_strands] at same
          obtain ⟨y, hy, there⟩ := kept (List.mem_append_left [S] mem) (X := { st with
            steps := st.steps + 1
            frames := { f with point := n, children := f.children ++ [S.id] } :: callers }) rfl rfl held
          exact (free y (same ▸ hy) there).elim
        | ret rs =>
          rcases ret_strands hss with same | ⟨_, _, _, same⟩ | ⟨_, _, _, same⟩ | ⟨_, _, _, same⟩
          · exact (always same).elim
          all_goals exact (never same rfl rfl).elim
        | share o' dest n => exact (never (ctlShare_strands hss) rfl rfl).elim
        | close handle dest n =>
          obtain ⟨_, _, _, _, same⟩ := ctlClose_strands hss
          exact (never same rfl rfl).elim
        | create kind w v dest n => exact (never (ctlCreate_strands hss) rfl rfl).elim
        | input dest n => exact (never (ctlInput_strands hss) rfl rfl).elim
        | host name args waits d ws n =>
          obtain ⟨_, same, _⟩ := ctlHost_strands hss
          exact (never same rfl rfl).elim
        | tail entry args rel => exact (never (Strands.tail_strands hss) rfl rfl).elim
        | endExecution name args status dest => exact (always (ctlEnd_strands hss)).elim
        | _ => exact False.elim rf.edge
    · have same := ReplaySteps.joining_strands hend hs hcomp hexh hp hmode hss
      exact (never same (goto_same _ _).1 (goto_same _ _).2).elim
    · rw [hh0] at held
      cases held
    · have same := ReplaySteps.resume_strands hend hs hcomp hexh hp hmode hss
      exact (never same (goto_same _ _).1 (goto_same _ _).2).elim

/-- The same of any step: one of the host or of the end of the execution leaves
each strand what it holds. -/
theorem ends_at {source : StepSource} (reach : R.run.Reached m) (step : stepAt R.code R.env m source = some m') {y : Strand P}
    (mem : y ∈ m.strands) (held : o ∈ y.holding) (free : ∀ y ∈ m'.strands, o ∉ y.holding) :
    ∃ s st f store evs n, source = .strand s ∧ o ∈ st.holding ∧ RunningFrame R.code R.env m s st f ∧
      execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] = .ok store evs (.atomicEnd n) ∧
      m'.store = store := by
  have shapes := (reached_inv1 reach.1 reach.2.2.1).1
  have found : m.strand? y.id = some y := strand?_of_nodup shapes.1 mem
  -- A strand whose record is as before still holds it.
  have changed : ¬ m'.strand? y.id = m.strand? y.id := fun same =>
    free y (List.mem_of_find?_eq_some (same.trans found)) held
  cases source with
  | terminate =>
    obtain ⟨_, _, _, same, _⟩ := stepAt_terminate step
    exact (free y (same ▸ mem) held).elim
  | host s =>
    obtain ⟨st, k, dest, writes, next, _, there, mem', id, _, _, same⟩ := HostCalls.produced_strands step
    have eq : y = st := by
      apply Classical.byContradiction
      intro ne
      have other : y.id ≠ s := fun e => ne (Option.some.inj ((e ▸ found).symm.trans there))
      have gone := ((frameRecords C P R.code R.env m m' (.host s) (Realized.run_at.mp reach.2.2.1) step).1 y.id other changed).1
      rw [found] at gone
      cases gone
    subst eq
    obtain ⟨z, hz, holds⟩ := kept mem' (X := { y with
      mode := .host k dest writes next (some (R.env.inputs.hostOutcome y.origin k)) }) rfl rfl held
    exact (free z (same ▸ hz) holds).elim
  | strand s =>
    have eq : y.id = s := by
      apply Classical.byContradiction
      intro other
      have gone := ((frameRecords C P R.code R.env m m' (.strand s) (Realized.run_at.mp reach.2.2.1) step).1 y.id other changed).1
      rw [found] at gone
      cases gone
    subst eq
    obtain ⟨m₂, e, next, rfl⟩ := ConsumeKeeps.stepBy_commit step
    obtain ⟨f, store, evs, n, running, row, stores⟩ := ends_step reach next found held free
    exact ⟨_, y, f, store, evs, n, rfl, held, running, row, stores⟩

end HoldingEnds
end Kernel
