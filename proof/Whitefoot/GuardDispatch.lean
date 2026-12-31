module

public import Whitefoot.GuardAllocation
public import Whitefoot.ConcurrencyProof.SerialMemberShared
public import Whitefoot.OwnProofs.ExitSeparate
public import Whitefoot.ConcurrencyProof.ReplaySteps

/-! # Allocation and external events at helper dispatch -/

@[expose] public section


namespace Kernel.GuardAllocation

variable {P : Type} {m n : Machine P} {o : StrandId}

/-- Includes the actual trace comparison independently of the input indices. -/
structure Dispatch (m n : Machine P) (o : StrandId) : Prop where
  counter : n.counts o = { m.counts o with acts := (m.counts o).acts + 1 }
  others : ∀ y, y ≠ o → n.counts y = m.counts y
  external : history n.trace = history m.trace

theorem Dispatch.checked (h : Dispatch m n o) :
    history n.trace = history m.trace ∧ (between? (m.counts o) (n.counts o)).isSome = true := by
  refine ⟨h.external, ?_⟩
  rw [h.counter]
  simp [between?]

private theorem install (m : Machine P) (s o : StrandId) (out : Store) (events : List RowEvent)
    (args : List (String × Held)) (next : Strand P) (eff : List Effect) :
    let u := ReplaySteps.rowMachine m s out events
    let k := u.counts o
    let act := (o, k.acts)
    let bound := ({ u with store := bindArgs u.store act args } : Machine P).emit s (bindEvents act args)
    Dispatch m (commit ((bound.setCounts o { k with acts := k.acts + 1 }).setStrand next) eff) o := by
  intro u k act bound
  have counts : ∀ y, u.counts y = m.counts y := ReplaySteps.rowMachine_counts m s out events
  constructor
  · change (bound.setCounts o { k with acts := k.acts + 1 }).counts o = _
    rw [StepWalk.counts_setCounts]
    unfold k
    rw [counts]
  · intro y ne
    change (bound.setCounts o { k with acts := k.acts + 1 }).counts y = _
    rw [StepWalk.counts_setCounts_other _ _ ne]
    unfold bound
    rw [StepWalk.counts_emit]
    exact counts y
  · change history bound.trace = history m.trace
    have binds := SerialJoins.changed_emit (fun _ => False)
      ({ u with store := bindArgs u.store act args } : Machine P) s (SerialLike.quiet_bind act args)
    refine binds.history.trans ?_
    change history u.trace = _
    unfold u ReplaySteps.rowMachine
    rw [ExitSeparate.noteClaims_trace]
    exact (SerialJoins.changed_emit (fun _ => False) ({ m with store := out } : Machine P)
      s (SerialMemberShared.quiet_row events)).history

variable {C : Type} [Code C P] {c : C} {env : Env} {s : StrandId}
  {st : Strand P} {f : Frame P} {below : List (Frame P)} {out : Store}
  {events : List RowEvent} {entry : P} {args : List (String × Held)}

theorem call {dests : List Place} {resume : P}
    (step : stepBy c env m s = some n) (found : m.strand? s = some st)
    (empty : st.pending = []) (mode : st.mode = .run) (stack : st.frames = f :: below)
    (row : execRow st.reach (Code.rowAt c f.point f.act) m.store [] =
      .ok out events (.call entry args dests resume)) : Dispatch m n f.origin := by
  obtain ⟨z, e, control, rfl⟩ := ReplaySteps.rowNextOf step found empty mode stack row
  simp only [applyControl] at control
  cases control
  exact install m st.id f.origin out events args _ _

theorem tail {rel : List (Place × (Owned → List ObjId))}
    (step : stepBy c env m s = some n) (found : m.strand? s = some st)
    (empty : st.pending = []) (mode : st.mode = .run) (stack : st.frames = f :: below)
    (row : execRow st.reach (Code.rowAt c f.point f.act) m.store [] =
      .ok out events (.tail entry args rel)) : Dispatch m n f.origin := by
  obtain ⟨z, e, control, rfl⟩ := ReplaySteps.rowNextOf step found empty mode stack row
  simp only [applyControl] at control
  split at control
  · cases control
  split at control
  · cases control
  cases control
  exact install m st.id f.origin out events args _ _

end Kernel.GuardAllocation
