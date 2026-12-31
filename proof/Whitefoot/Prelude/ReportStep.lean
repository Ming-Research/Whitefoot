module

public import Whitefoot.Prelude.LinkedReports
public import Whitefoot.GuardAllocation
public import Whitefoot.ConcurrencyProof.ReplaySteps

/-! # The actual input index at a supplied report instruction -/

@[expose] public section


namespace Kernel.Prelude

variable {P C : Type} [Code C P] {c : C} {env : Env} {m n : Machine P}
  {s : StrandId} {st : Strand P} {f : Frame P} {below : List (Frame P)}
  {dest : Place} {next : P}

private theorem written {v : Held} {holding : List ObjId}
    (write : lifecycleWrite m s holding dest v = .ok n) :
    n.store.get? dest = some v := by
  unfold lifecycleWrite at write
  dsimp only at write
  split at write
  · rename_i store _ put
    cases write
    rw [Machine.emit_store]
    exact StateProof.get?_put_self put
  · cases write

/-- A report advances just the issuing origin's input stream. Even an
input equal to the preceding one cannot count as a private allocation. -/
theorem input_dispatch (step : stepBy c env m s = some n)
    (found : m.strand? s = some st) (empty : st.pending = []) (mode : st.mode = .run)
    (stack : st.frames = f :: below)
    (row : execRow st.reach (Code.rowAt c f.point f.act) m.store [] =
      .ok m.store [] (.input dest next)) :
    let k := m.counts f.origin
    n.store.get? (st.reached dest) = some (env.inputs.inputValue f.origin k.inputs) ∧
    n.counts f.origin = { k with inputs := k.inputs + 1 } ∧
    (∀ y, y ≠ f.origin → n.counts y = m.counts y) ∧
    GuardAllocation.between? k (n.counts f.origin) = none ∧
    n.strands = Strands.setL m.strands { st with
      steps := st.steps + 1, frames := { f with point := next } :: below } := by
  obtain ⟨z, e, control, rfl⟩ := ReplaySteps.rowNextOf step found empty mode stack row
  have stacks := ReplaySteps.input_strands control
  rw [ReplaySteps.rowMachine_strands] at stacks
  simp only [applyControl] at control
  split at control
  · rename_i u write
    cases control
    have got := written write
    rw [ReplaySteps.rowMachine_counts] at got
    let k := (ReplaySteps.rowMachine m st.id m.store []).counts f.origin
    let used := { k with inputs := k.inputs + 1 }
    have same : k = m.counts f.origin := ReplaySteps.rowMachine_counts _ _ _ _ _
    have updated := StepWalk.counts_setCounts u f.origin used
    refine ⟨got, ?_, ?_, ?_, stacks⟩
    · exact updated.trans (by unfold used; rw [same])
    · intro y ne
      exact (StepWalk.counts_setCounts_other u used ne).trans
        ((StepWalk.lifecycleWrite_counts write y).trans (ReplaySteps.rowMachine_counts _ _ _ _ y))
    · change GuardAllocation.between? (m.counts f.origin) ((u.setCounts f.origin used).counts f.origin) = none
      rw [updated]
      unfold used
      rw [same]
      simp [GuardAllocation.between?]
  · cases control

end Kernel.Prelude
