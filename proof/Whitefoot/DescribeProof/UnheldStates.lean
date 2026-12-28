import Whitefoot.ConcurrencyProof.CleanupOwned
import Whitefoot.DescribeProof.Others
import Whitefoot.OwnProofs.UnheldStates
import Whitefoot.StateProof.ValueFrames

/-!
# The state of an object no strand holds stays of its type (#2011)

A step at a machine where no strand holds an object leaves its state as it was,
or without a value after release or delivery to a close (`UnheldStates.step_left`).
The invariants of a value's type read that value and the constants alone
(`invariantsMet_store`), so the state meets after the step what it met before
(`stateMeets_step`). `stateMeets_kept` takes what the one step left, so an
argument over an execution prefix needs no premise about other executions.
-/

namespace Kernel
namespace DescribeProof
namespace UnheldStates

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}

/-- What an unheld state meets survives a step that left it as `Left` says. -/
theorem stateMeets_kept {m m' : Machine SourcePt}
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    {from_ : StepSource} (step : stepAt (R.started src start received) env m from_ = some m')
    {o : ObjId} (left : Kernel.UnheldStates.Left o m m') (unheld : ∀ y ∈ m.strands, o ∉ y.holding)
    (here : m.obj? o ≠ none) {ty : (R.setting src).Ty}
    (met : R.StateMeets src m o ty) : R.StateMeets src m' o ty := by
  intro _
  obtain ⟨live, value⟩ := met unheld
  have life := (OtherStep.Inv.step (OtherStep.Inv.path reach (OtherStep.Inv.start (R.started src start received)))
    step).life o
  obtain ⟨ob, found⟩ := Option.ne_none_iff_exists'.mp here
  have next : ∀ ob', m'.obj? o = some ob' → ob'.kind = ob.kind ∧ (ob.live = false → ob'.live = false) := by
    intro ob' found'
    rw [found, found'] at life
    exact ⟨life.1, life.2.2.1⟩
  rcases left with same | ⟨gone, ob0, found0, dead⟩ | ⟨gone, ob0, found0, dead⟩
  · have look : m'.store.get? { root := .state o, path := [] } = m.store.get? { root := .state o, path := [] } :=
      StateProof.get?_of_same_root _ same
    refine ⟨fun ob' found' shared alive => ?_, fun v holds => ?_⟩
    · obtain ⟨kind, ends⟩ := next ob' found'
      rw [look]
      refine live ob found (kind.symm.trans shared) ?_
      cases state : ob.live with
      | true => rfl
      | false =>
        rw [ends state] at alive
        cases alive
    · rw [look] at holds
      obtain ⟨typed, invariants⟩ := value v holds
      exact ⟨typed, StateProof.invariantsMet_store
        (Others.constants_kept (R := R) (src := src) (received := received) reach (reach.tail step)) invariants⟩
  · obtain rfl := Option.some.inj (found.symm.trans found0)
    refine ⟨fun ob' found' _ alive => ?_, fun v holds => ?_⟩
    · rw [(next ob' found').2 dead] at alive
      cases alive
    · have none_ : m'.store.get? { root := .state o, path := [] } = none := gone
      rw [none_] at holds
      cases holds
  · refine ⟨fun ob' found' _ alive => ?_, fun v holds => ?_⟩
    · obtain rfl := Option.some.inj (found0.symm.trans found')
      exact Bool.noConfusion (dead.symm.trans alive)
    · change m'.store.root? (.state o) = some (.owned v) at holds
      rw [gone] at holds
      cases holds

/-- A step made where no strand holds the object `o` keeps what its state
meets. -/
theorem stateMeets_step {w : Witness R} {permits : HostPermits}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {m m' : Machine SourcePt}
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    {from_ : StepSource} (step : stepAt (R.started src start received) env m from_ = some m')
    {o : ObjId} (unheld : ∀ y ∈ m.strands, o ∉ y.holding) (here : m.obj? o ≠ none) {ty : (R.setting src).Ty}
    (met : R.StateMeets src m o ty) : R.StateMeets src m' o ty :=
  stateMeets_kept reach step (Kernel.UnheldStates.step_left (R := w.realized src env start received)
    (Others.owned_reached h free reach).1 step unheld here) unheld here met

end UnheldStates
end DescribeProof
end Kernel
