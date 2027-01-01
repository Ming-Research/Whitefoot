module

public import Whitefoot.DescribeProof.JoinStarts

/-!
# Where a joined context returned its result (part L8, #2187)

A context whose result a binding takes has a frame until it completes
(`Owing.Ok.result`). Its first step leaving no frame is therefore a row
returning from its only frame. The one destination forces one value. Tracing
the completed record back from the join to that step also shows that the
frame was never ready again.
-/

@[expose] public section


namespace Kernel.DescribeProof.ChildReturn

open CallProof ReadyArrivalsProof

section Step

variable {C P : Type} {new : ActId → Prop} {fs gs : List (Frame P)} {md md' : Mode P}
  {f : Frame P} {ctl : Control P} {m n : Machine P} {env : Env} {x y : Strand P} {dest : Place}

theorem last_move [Code C P] {c : C} (move : Move c new fs md gs md') (some_ : fs ≠ []) (empty : gs = []) :
    md = .run ∧ ∃ h, fs = [h] := by
  cases move with
  | still _ _ _ => exact absurd empty some_
  | leaveNone => exact absurd rfl some_
  | @ret f _ _ _ => exact ⟨rfl, f, by rw [empty]⟩
  | inOrder _ _ => exact absurd empty (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
  | _ => cases empty

theorem last_row (move : RowMove new ctl f fs gs md) (empty : gs = []) : ∃ rs, ctl = .ret rs := by
  cases move with
  | ret eq => exact ⟨_, eq⟩
  | inOrder _ _ => exact absurd empty (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
  | _ => cases empty

/-- The only return that leaves a new record for a context with a destination
keeps the value of the return. -/
theorem result_of {rs : List Owned} {acc : List Access} {eff es : List Effect}
    (control : applyControl env m x f [] (.ret rs) acc eff = .next n es)
    (to_ : x.resultTo = some dest) (mem : y ∈ n.strands) (fresh : y ∉ m.strands) :
    y.id = x.id ∧ y.result = some (.owned (packResults rs)) := by
  have one : rs.length = 1 := by
    refine Classical.byContradiction fun bad => ?_
    simp [applyControl, to_, bad] at control
    repeat' split at control
    all_goals first
      | (cases control; done)
      | (cases control; rw [Machine.emit_strands] at mem; exact fresh mem)
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 one
  simp [applyControl, to_] at control
  repeat' split at control
  all_goals first
    | (cases control; done)
    | (cases control; rw [Machine.emit_strands] at mem; exact absurd mem fresh)
    | (cases control
       rw [Strands.setStrand_strands, Machine.lastReturn_strands] at mem
       obtain rfl := (out_set mem).resolve_right fresh
       exact ⟨rfl, rfl⟩)

/-- The step that left a completed record with a destination. -/
theorem finished [Code C P] {c : C} {from_ : StepSource}
    (step : stepAt c env m from_ = some n)
    (bound : ∀ z ∈ m.strands, z.resultTo = some dest → z.completed = false → z.frames ≠ [])
    (mem : y ∈ n.strands) (fresh : y ∉ m.strands) (to_ : y.resultTo = some dest)
    (done_ : y.completed = true) (empty : y.frames = []) :
    ∃ under h store events rs, Ready m y.id h ∧ m.strand? y.id = some under ∧ under.frames = [h] ∧
      under.resultTo = some dest ∧
      execRow under.reach (Code.rowAt c h.point h.act) m.store [] = .ok store events (.ret rs) ∧
      y.result = some (.owned (packResults rs)) := by
  cases from_ with
  | terminate =>
    have same : n.strands = m.strands := by
      simp only [stepAt, terminateStep] at step
      repeat' split at step
      all_goals first | (cases step; done) | (cases step; rfl)
    rw [same] at mem
    exact absurd mem fresh
  | host s =>
    obtain ⟨_, _, _, _, _, _, _, _, _, active, _, strands⟩ := HostCalls.produced_strands step
    rw [strands] at mem
    obtain rfl := (out_set mem).resolve_right fresh
    cases active.symm.trans done_
  | strand s =>
    have own : stepBy c env m s = some n := step
    obtain ⟨u, es, raw⟩ := stepBy_next own
    have eq : n = commit u es := ReplaySteps.commitOf own raw
    obtain ⟨_, ⟨x, found, active⟩, _⟩ := stepStrand_next_shape raw
    have here : y ∈ u.strands := by rw [eq] at mem; exact mem
    have moves := (strand_moves (new := fun _ => True) found (fun _ _ _ _ _ => trivial) raw y here).resolve_left fresh
    obtain ⟨move, toX, _⟩ := moves.resolve_right fun born => by
      obtain ⟨_, _, _, _, _, single, _⟩ := born
      rw [empty] at single
      cases single
    have target := toX.symm.trans to_
    have has := bound x (List.mem_of_find?_eq_some found) target active
    obtain ⟨mode, h, stack⟩ := last_move move has empty
    have due : x.pending = [] := by
      cases owes : x.pending with
      | nil => rfl
      | cons p ps =>
        obtain ⟨z, _, pend, eq'⟩ := ReplaySteps.pendingNext own found owes
        have there : y ∈ z.strands := by rw [eq'] at mem; exact mem
        rcases ReplaySteps.pending_strands pend with ⟨_, _, _, same⟩ | ⟨_, _, same⟩
        all_goals
          rw [same] at there
          obtain rfl := (out_set there).resolve_right fresh
          exact absurd empty has
    obtain ⟨store, events, ctl, stamp, windows, z, _, row, control, eq'⟩ :=
      ReplaySteps.rowNextWith own found due mode stack
    have there : y ∈ z.strands := by rw [eq'] at mem; exact mem
    have new_ : y ∉ (m.afterStampedRow x.id store events stamp).strands := by
      rw [ReplaySteps.stamped_strands]
      exact fresh
    have moved := (control_ran (c := c) (new := fun _ => True) (st := { x with steps := x.steps + 1, windows }) stack
      mode ⟨_, _, _, _, row⟩ (fun _ _ => trivial) control y there).resolve_left new_
    obtain ⟨move', _⟩ := moved.resolve_right fun born => by
      obtain ⟨_, _, _, _, _, single, _⟩ := born.1
      rw [empty] at single
      cases single
    obtain ⟨rs, rfl⟩ := last_row move' empty
    obtain ⟨id_, result⟩ := result_of control target there new_
    change y.id = x.id at id_
    have which : y.id = s := id_.trans (ReplaySteps.foundId found)
    rw [which]
    exact ⟨x, h, store, events, rs, ⟨running_of_stepAt step, x, found, active, due, mode, [], stack⟩,
      found, stack, target, row, result⟩

end Step

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {y : Strand SourcePt} {dest : Place}

/-- Read a completed context back to the machine where its last frame ran.
The machines after that row already have the completed record. -/
theorem returned (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (to_ : y.resultTo = some dest) (done_ : y.completed = true) :
    ∀ (prior : List (Machine SourcePt)) (m : Machine SourcePt),
      Execution (R.started src start received) env (m :: prior) → y ∈ m.strands →
      ∃ under n later k rs atEnd, FrameReturns R src (m :: prior) y.id under n later k rs atEnd ∧
        under.frames = [k] ∧ under.resultTo = some dest ∧ y.result = some (.owned (packResults rs)) := by
  intro prior
  induction prior with
  | nil =>
    intro m ex mem
    obtain rfl : m = Machine.start (R.started src start received) := ex
    obtain rfl := List.mem_singleton.1 mem
    cases done_
  | cons n prior ih =>
    intro m ex mem
    obtain ⟨⟨from_, step⟩, before⟩ := execution_tail ex
    have reach := newest_reached ex
    have gone : ∀ k, ¬ Ready m y.id k := by
      rintro k ⟨_, x, found, active, _⟩
      obtain rfl := Option.some.inj ((strand?_of_nodup (strandIds_nodup reach) mem).symm.trans found)
      cases active.symm.trans done_
    by_cases old : y ∈ n.strands
    · obtain ⟨under, n0, later, k, rs, atEnd, ends, rest⟩ := ih n before old
      refine ⟨under, n0, later, k, rs, atEnd, ⟨ends.before.trans (List.suffix_cons _ _), ends.ready, ?_,
        ends.running, ends.row⟩, rest⟩
      intro z tail sub size
      rcases List.suffix_cons_iff.1 sub with eq | shorter
      · injection eq with same _
        rw [same]
        exact fun _ => gone k
      · exact ends.last z tail shorter size
    obtain ⟨rows, settle⟩ := JoinStarts.code_kept h
    have owed := Owing.all rows settle (newest_reached before)
    have agreed := (h.runsAt free reach).source
    have empty := ((reached_strands agreed.1 agreed.2.2.1).2.2 y mem).done done_
    obtain ⟨under, k, store, events, rs, ready, found, single, target, ran, value⟩ :=
      finished step (fun z hz toZ => ((owed z hz).result (by rw [toZ]; rfl)).2) mem old to_ done_ empty
    refine ⟨under, n, prior, k, rs, n.afterRow y.id store events,
      ⟨List.suffix_cons _ _, ready, ?_, found, store, events, ran, rfl⟩, single, target, value⟩
    intro z tail sub size _
    rcases List.suffix_cons_iff.1 sub with eq | shorter
    · injection eq with same _
      rw [same]
      exact gone k
    · have := shorter.length_le
      simp only [List.length_cons] at this
      omega

end Kernel.DescribeProof.ChildReturn
