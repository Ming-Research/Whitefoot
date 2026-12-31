module

public import Whitefoot.DescribeProof.Returns.ObservationOrigin
public import Whitefoot.DescribeProof.ClauseReads.CallsKeep
public import Whitefoot.DescribeProof.Returns.ObservationSteps

/-!
# Auxiliary contents at the end of an earlier body call

The callee segment starts after the call step and stops before the
return row. Include both, stopping before the control writes the result.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open CallWrites DescribeProof DescribeProof.RootsLive

section
variable {C P T : Type} [Code C P] [DecidableEq T] {R : Realized C P T}
  {m first n : Machine P} {W : Ongoing R.run}

private theorem lower_path {c : C} {env : Env} {s : StrandId} {d k : Nat}
    (path : DirectPath c env s d m n) (le : k ≤ d) : DirectPath c env s k m n := by
  induction path with
  | refl => exact .refl _
  | step _ _ _ src step deep direct _ ih =>
    exact .step _ _ _ src step (fun x found => Nat.lt_of_le_of_lt le (deep x found)) direct ih

theorem append_path {c : C} {env : Env} {s : StrandId} {d : Nat}
    (path : DirectPath c env s d first m) (rest : DirectPath c env s d m n) :
    DirectPath c env s d first n := by
  induction path with
  | refl => exact rest
  | step _ _ _ src step deep direct _ ih => exact .step _ _ _ src step deep direct (ih rest)

/-- The first step pushes a callee. The return alternative of
`call_goes` would require the same row to have two controls. -/
private theorem body_path {st : Strand P} {f : Frame P} {store : Store} {events : List RowEvent}
    {entry resume : P} {params : List (String × Held)} {dests : List Place}
    (during : W.At m) (start : R.run.Reached m) (reach : R.run.Reached n)
    (found : m.strand? W.call.strand = some st) (stack : st.frames = f :: W.below)
    (row : R.result m st f = .ok store events (.call entry params dests resume))
    (direct : Direct R.code R.env m)
    (step : stepBy R.code R.env m W.call.strand = some first)
    (path : DirectPath R.code R.env W.call.strand st.frames.length first n) :
    DirectPath R.code R.env W.call.strand W.call.depth m n := by
  have taken : stepAt R.code R.env m (.strand W.call.strand) = some first := step
  have next := reach.earlier (start.2.2.1.tail (src := .strand W.call.strand) taken) (CallScope.reaches_of_above (Realized.run_passesAbove.mpr path.above))
  refine .step _ _ _ _ taken ?_ direct (lower_path path (Nat.le_of_lt (call_deep during st found)))
  rcases call_goes start during (next.edge (src := .strand W.call.strand) start.2.2.1 taken) taken direct with deep |
      ⟨x, g, _, _, _, from_, _, _, frames, ret⟩
  · exact deep
  obtain rfl := Option.some.inj (found.symm.trans from_.2.2.1)
  obtain rfl := (List.cons.inj (stack.symm.trans frames)).1
  rw [row] at ret
  cases ret

theorem SupportWindow.through_row {st : Strand P} {f : Frame P} {callers : List (Frame P)}
    {store : Store} {events : List RowEvent} {ctl : Control P} {base c : Place} {j : Nat} {b : T}
    (h : SupportWindow W c j b) (origin : ObservationOrigin W first m base)
    (fixed : ∀ x, c.root ≠ .constant x)
    (addr : RowEdit.addressTy R.tc first.store (R.run.rootTy W.below first.store) c = some b)
    (path : DirectPath R.code R.env W.call.strand W.call.depth m n) (reach : R.run.Reached n)
    (run : RunningFrame R.code R.env n W.call.strand st f) (stack : st.frames = f :: callers)
    (row : R.result n st f = .ok store events ctl) :
    ownedAt store (c.below [j]) = ownedAt m.store (c.below [j]) := by
  obtain ⟨_, _, initial, here⟩ := origin.running
  have total := append_path origin.path path
  have start := reach.earlier (Realized.run_at.mpr (initial.1.trans origin.path.reaches))
    (CallScope.reaches_of_above (Realized.run_passesAbove.mpr path.above))
  have live := goes_before start.2.2.1 (Realized.run_passesAbove.mpr path.above) run.2.1
  have before := h.from_entry origin.during initial here origin.chosen fixed origin.path start (fun _ => live) addr
  have after := h.from_entry origin.during initial here origin.chosen fixed total reach (fun _ => run.2.1) addr
  have during := (origin.during.steps (Realized.run_at.mpr initial.1) (total.onRun R) reach (fun _ => run.2.1)).1
  have run := (Realized.run_running (R := R)).mpr run
  obtain ⟨_, _, _, _, _, _, atNode⟩ := SharesKept.at_of reach run row
  let d := SharesKept.contextOf reach (allAgree_of_agreeing returnAgrees R.run n reach) run stack row atNode
  exact (SupportWindow.row d h during rfl stack after.1).2.1.trans (after.2.trans before.2.symm)

end

variable {R : Reader} {src : SourceProgram} {w : Witness R} {permits : HostPermits}
  {env : Env} {start : EntryStart} {received : start.Formed}

/-- The saved caller may be several frames below the last running row.
The comparison uses the caller's own depth along the entire segment. -/
theorem support_body {now made first atEnd : Machine SourcePt} {prior earlier : List (Machine SourcePt)}
    (lands : LandsAt w permits src env start received now)
    (ex : Execution (R.started src start received) env (now :: prior))
    (direct : ∀ k l, (k :: l) <:+ prior → Direct (R.started src start received) env k)
    {W : Ongoing (w.realized src env start received).run} {base c : Place} {j : Nat} {b : R.BodyTy}
    (origin : ObservationOrigin W first made base) (h : SupportWindow W c j b)
    (fixed : ∀ x, c.root ≠ .constant x)
    (addr : RowEdit.addressTy (R.cells src) first.store
      ((w.realized src env start received).run.rootTy W.below first.store) c = some b)
    {act : ActId} {f g : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
    {entry resume : SourcePt} {params : List (String × Held)} {dests : List Place} {rs : List Owned}
    (row : CallRow R src prior W.call.strand act made earlier f strand store events (.call entry params dests resume))
    (ours : f.act = W.call.act) (ends : CalleeEnds R src prior W.call.strand f.act earlier g rs atEnd) :
    ownedAt atEnd.store (c.below [j]) = ownedAt made.store (c.below [j]) := by
  have atCall := lands.earlier ex row.before
  obtain ⟨during, _, st, found, stack⟩ := origin.ready atCall.source row.ready ours
  obtain rfl := Option.some.inj (row.running.symm.trans found)
  obtain ⟨under, n, later, below, callers, returns, after, frames, caller⟩ := ends.returns
  have last := lands.earlier ex returns.before
  obtain ⟨n₁, step, path⟩ := callee_path ex direct row returns after frames caller
    (fun k l sub g' ready own =>
      (Others.read_ready (lands.earlier ex sub).toLandsAt ready).trans
        (own.trans (Others.read_ready atCall.toLandsAt row.ready).symm))
  have segment := body_path during atCall.source last.source row.running stack row.row
    (direct _ _ row.before) step path
  obtain ⟨live, y, lookup, _, pending, mode, _⟩ := returns.ready
  obtain rfl := Option.some.inj (returns.running.symm.trans lookup)
  obtain ⟨out, evs, ret, rfl⟩ := returns.row
  rw [Machine.afterRow_store]
  exact h.through_row origin fixed addr segment last.source
    ⟨last.reaches, live, lookup, pending, mode, _, frames⟩ frames ret

end Kernel.ReferentVersions
