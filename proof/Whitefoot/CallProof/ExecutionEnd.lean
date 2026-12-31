module

public import Whitefoot.CallStatements
public import Whitefoot.ConcurrencyProof.FrameStep
public import Whitefoot.ConcurrencyProof.ReplaySteps
public import Whitefoot.OwnProofs.RowFormedStep
public import Whitefoot.SafetyMachine

/-! # The step that ends an execution (HOST-2, EXEC-8)

A step keeps the trace and changes what a place holds only by an access that
writes over it or by beginning or ending its activation. A step that ends the
execution is the host's termination, the root context's return or a row that
ends in an end event, and none of them begins or ends an activation.
-/

@[expose] public section


namespace Kernel
namespace ExecutionEnd

variable {C P : Type} [Code C P] {c : C} {env : Env} {m n : Machine P} {src : StepSource}

/-- No step follows an end. -/
theorem final (ended : n.ended.isSome = true) (src : StepSource) : stepAt c env n src = none := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ended
  cases src with
  | strand s => simp [stepAt, stepBy, stepStrand, hv]
  | host s => simp [stepAt, Machine.hostMay, hv]
  | terminate => simp [stepAt, Machine.hostMay, hv]

/-- The step that ends an execution keeps the activations. -/
theorem keepsActs (step : stepAt c env m src = some n) (running : m.ended = none) (ended : n.ended ≠ none) :
    n.store.acts = m.store.acts := by
  rcases endsOnlyByItsSource C P c env m n src step running ended with
    rfl | ⟨s, fs, ctl, rfl, ⟨st, f, store, evs, look, pending, mode, frames, exec⟩, how⟩
  · simp only [stepAt] at step
    split at step
    · unfold terminateStep at step
      split at step
      · split at step
        · cases step
          rfl
        · cases step
      · cases step
    · cases step
  · obtain ⟨stamp, windows, m₂, e, control, eq⟩ :=
      ReplaySteps.rowNextOfWith (show stepBy c env m s = some n from step) look pending mode frames exec
    have row : (m.afterStampedRow st.id store evs stamp).store.acts = m.store.acts := by
      rw [ReplaySteps.stamped_store]
      exact RowFormedStep.row_acts exec
    rw [eq]
    show m₂.store.acts = m.store.acts
    refine Eq.trans ?_ row
    rcases how with ⟨root, rfl, results, rfl⟩ | ⟨fn, args, status, dest, rfl⟩
    · have empty : st.id = [] := (ReplaySteps.foundId look).trans root
      rw [empty]
      simp only [applyControl, empty, List.isEmpty_nil, Bool.and_self, ↓reduceIte] at control
      split at control
      · cases control
      · cases control
        rw [Machine.emit_store]
    · simp only [applyControl] at control
      split at control
      · cases control
      · cases control
        show (Machine.emit _ _ _).store.acts = _
        rw [Machine.emit_store]

end ExecutionEnd

open ExecutionEnd in
theorem endKeepsProducedEffects : EndKeepsProducedEffects := by
  intro C P _ c env m m' src p reach running step ended
  have not_none : m'.ended ≠ none := fun h => by rw [h] at ended; cases ended
  refine ⟨(FrameStep.stepAt_rel (FrameStep.inv_reaches reach (FrameStep.inv_start c)) step).trace,
    fun src' => final ended src', fun untouched => ?_⟩
  refine Classical.byContradiction fun changed => ?_
  rcases frameWrites C P c env m m' src p reach step changed with
    ⟨e, he, a, kind, writes, over⟩ | ⟨act, name, _, moved⟩
  · have none := List.all_eq_true.mp untouched e he
    rw [kind] at none
    simp [writes, over] at none
  · exact moved (by rw [keepsActs step running not_none])

end Kernel
