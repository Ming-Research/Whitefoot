import Whitefoot.OwnProofs.CaptureWaitTurns
import Whitefoot.OwnProofs.CaptureOther
import Whitefoot.OwnProofs.ExitControlSame

/-! # Bindings from the entering row at the last guard observation -/

namespace Kernel.CaptureArrival

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]
  {d : RowDone C P Ty} {p : P} {y : Strand P} {n : Machine P}
  {ms : Nat → Machine P} {ss : Nat → StepSource} {start i : Nat}

private theorem Paused.enter_store (wait : Paused d p y)
    (step : stepBy d.R.code d.R.env d.m d.strand = some n) : n.store = d.store := by
  obtain ⟨rest, stack⟩ := d.running.2.2.2.2.2
  have result := d.result
  rw [d.starts] at result
  obtain ⟨u, e, control, rfl⟩ := ReplaySteps.rowNextOf step d.running.2.2.1
    d.running.2.2.2.1 d.running.2.2.2.2.1 stack result
  change u.store = d.store
  refine Eq.trans ?_ (ReplaySteps.rowMachine_store d.m d.st.id d.store d.events)
  cases wait.mode with
  | all ctl _ => rw [ctl] at control; exact ControlSame.join_store control
  | one ctl _ _ _ _ => rw [ctl] at control; exact ControlSame.joinOne_store control
  | guard ctl _ => rw [ctl] at control; exact ControlSame.atomicBegin_store control

/-- No agreement after the guard is needed. The strand's own retries
leave the store alone, and intervening turns cannot edit this activation.
In particular this does not freeze the contents of a shared object. -/
theorem WaitingOn.bindings (history : WaitingOn d p ms ss start i y)
    (past : ∀ j, start < j → j < i → d.R.Reached (ms j) ∧ d.R.Arrival (ms j) ∧
      (ms j).ended = none ∧ d.R.Goes (ms j) (ss j) (ms (j+1))) (name : String) :
    (ms i).store.root? (.binding d.f.act name) = d.store.root? (.binding d.f.act name) := by
  induction history with
  | enter _ _ step _ wait => rw [wait.enter_store step]
  | @other j x prior away step _ ih =>
    obtain ⟨lt, _, _, look, wait⟩ := prior.current
    obtain ⟨reach, arrival, live, goes⟩ := past j lt (Nat.lt_succ_self _)
    obtain ⟨f, rest, frames, act, _, _⟩ := wait.stack
    have mem : f ∈ x.frames := by rw [frames]; exact List.mem_cons_self
    have eq := other_binding reach arrival live step goes look mem away name
    rw [act] at eq
    exact eq.trans (ih fun k lo hi => past k lo (Nat.lt_succ_of_lt hi))
  | retry prior _ step found wait ih =>
    obtain ⟨_, _, _, look, paused⟩ := prior.current
    obtain ⟨z, hit, result⟩ := paused.turn look step
    have eq := Option.some.inj (hit.symm.trans found)
    subst z
    rcases result with ⟨_, _, store⟩ | ⟨run, _⟩
    · rw [store]
      exact ih fun k lo hi => past k lo (Nat.lt_succ_of_lt hi)
    · cases wait.mode with
      | all _ mode | one _ _ _ _ mode | guard _ mode => rw [run] at mode; contradiction

/-- Recover the same whole-state reference at acquisition. Its declared
type comes from the last waiting machine, before taking the step. -/
theorem WaitingOn.acquired {o : ObjId} {hd : Atomic} {seen : List (Held × Nat)}
    {name : String} {obj : ObjId} {z : Strand P}
    (history : WaitingOn d p ms ss start i y)
    (past : ∀ j, start < j → j < i → d.R.Reached (ms j) ∧ d.R.Arrival (ms j) ∧
      (ms j).ended = none ∧ d.R.Goes (ms j) (ss j) (ms (j+1)))
    (reach : d.R.Reached (ms i)) (mode : y.mode = .atomic o hd seen p)
    (turn : ss i = .strand d.strand)
    (step : stepAt d.R.code d.R.env (ms i) (ss i) = some (ms (i+1)))
    (found : (ms (i+1)).strand? d.strand = some z) (run : z.mode = .run)
    (binder : name ∈ d.b.atomicBinders)
    (saved : d.store.root? (.binding d.f.act name) = some (.ref ⟨.state obj, []⟩)) :
    (ms (i+1)).store.root? (.binding d.f.act name) = some (.ref ⟨.state obj, []⟩) ∧
      ∃ t, d.b.decl? name = some (t, .ref) ∧
        d.R.rootTy z.frames (ms (i+1)).store (.state obj) = some t := by
  obtain ⟨_, _, _, look, wait⟩ := history.current
  have bound := (history.bindings past name).trans saved
  rw [turn] at step
  change stepBy d.R.code d.R.env (ms i) d.strand = some (ms (i+1)) at step
  have stored : (ms (i+1)).store = (ms i).store := by
    obtain ⟨u, e, taken, eq⟩ := ConsumeKeeps.stepBy_commit step
    obtain ⟨live, ⟨x, hit, going⟩, more⟩ := stepStrand_next_shape taken
    have same := Option.some.inj (look.symm.trans hit)
    subst x
    rw [eq]
    exact StackOrder.atomic_store (u := u) live look going more wait.empty mode taken
  rw [stored]
  refine ⟨bound, ?_⟩
  obtain ⟨w, hit, result⟩ := wait.turn look step
  have eq := Option.some.inj (hit.symm.trans found)
  subst w
  rcases result with ⟨again, _, _⟩ | ⟨_, f, rest, frames, moved, act, _⟩
  · cases again.mode with
    | all _ h | one _ _ _ _ h | guard _ h => rw [run] at h; contradiction
  · obtain ⟨g, tail, stack, _, point, _⟩ := wait.stack
    have equal := (List.cons.inj (frames.symm.trans stack)).1
    subst g
    have here : d.R.nodeOf f.point = some (d.fn, d.j) := by rw [point]; exact d.point
    rw [← act] at bound
    obtain ⟨t, decl, ty⟩ := StepShares.binder_type reach (List.mem_of_find?_eq_some look)
      frames here d.body binder bound
    obtain ⟨k, dest, _⟩ := wait.edge
    refine ⟨t, decl, ?_⟩
    rw [moved]
    unfold SeqRun.rootTy
    rw [stackRootTy_point here dest, ← frames]
    exact ty

end Kernel.CaptureArrival
