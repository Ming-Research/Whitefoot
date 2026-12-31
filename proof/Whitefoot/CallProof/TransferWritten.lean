module

public import Whitefoot.CallProof.CallWritten

/-!
# The writes of an activation a transfer begins [CALL-6, EFF-2]

A self transfer replaces the activation that was running, and the replaced
activation's cleanup comes before the new one first runs. The new activation's
row selects what it may write from its own entry bindings, and the roots of its
callers are still those older than the activation replaced: the cleanup drops
the bindings between. `CallTurns.of_transfer` follows the interval from the
transfer's own step, so that a write during the cleanup is covered too.
-/

@[expose] public section


namespace Kernel
namespace CallWrites

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {w : Ongoing R.run}

/-- The call as the activation numbered `n` goes on with it, whose written
places are those its own entry bindings select in the store `s`. The roots
older than the call stay those of the activation it replaced. -/
def Ongoing.transferred (w : Ongoing R.run) (n : Nat) (later : w.call.act.2 ≤ n) (s : Store) : Ongoing R.run :=
  { w.atNumber n later with chosen := fun c => c ∈ writeEntryPlaces s w.body (w.call.act.1, n) }

omit [DecidableEq Ty] in
/-- The transfer's step leaves the new activation on top with nothing written
through it yet, so its own selections bound it from there. -/
theorem Ongoing.At.transferred {n : Nat} {later : w.call.act.2 ≤ n} {m : Machine P} {st : Strand P} {g : Frame P}
    (now : (w.atNumber n later).At m) (found : m.strand? w.call.strand = some st)
    (stack : st.frames = g :: w.below) (mode : st.mode = .run) : (w.transferred n later m.store).At m := by
  obtain ⟨st', above, k, there, frames, act, _, holding, _⟩ := now.stack
  obtain rfl := Option.some.inj (found.symm.trans there)
  have frames : st.frames = above ++ k :: w.below := frames
  have empty : above = [] := by
    have size := congrArg List.length (stack.symm.trans frames)
    simp only [List.length_cons, List.length_append] at size
    exact List.length_eq_zero_iff.mp (by omega)
  subst empty
  refine ⟨now.body, ⟨within_writes, now.live.2⟩, now.depth, now.drops, st, [], k, found, frames, act,
    fun _ h => (by cases h), holding, ?_⟩
  intro _ _ _ _ _ waits
  rw [mode] at waits
  cases waits

end CallWrites

namespace CallProof

open CallWrites

variable {T K C P Ty : Type} [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] [DecidableEq Ty]
  {R : Realized C P Ty} {w : Ongoing R.run} {prog : Prog T K} {r : Realization T P} {ms : Nat → Machine P}
  {p j a₀ e : Nat}

omit [Code C P] [DecidableEq Ty] in
/-- What an activation's written entries select from its entry bindings lies at
roots its parameters refer to. -/
theorem selected_refers {S : Store} {b : Body Ty} {act : ActId} {q : Place} (mem : q ∈ writeEntryPlaces S b act) :
    RefersTo S act q.root ∧ (StorePlain S → ¬ CopyRoot q.root) := by
  obtain ⟨e, _, _, h, root, selected⟩ := writeEntry_iff.mp mem
  refine held_refers (path := e.path) root ?_
  change q ∈ ((rowSels e.path.steps h.sel?).map Sel.places).getD []
  cases sel : rowSels e.path.steps h.sel? with
  | none =>
    rw [sel] at selected
    exact absurd selected List.not_mem_nil
  | some x =>
    rw [sel] at selected
    exact selected

/-- A transfer of the tracked activation begins an interval as a call does. The
new activation first runs at turn `a₀`, after the cleanup. -/
theorem CallTurns.of_transfer {k : Nat} {le : w.call.act.2 ≤ k} {s : StrandId} {st : Strand P}
    (premises : RowPremises prog R.code r R.env ms p)
    (untouched : ∀ i s st g A, BeginsAt R.code R.env (ms i) s st g (ms (i + 1)) A → i < p → ¬ SuppliedRun r ms p A →
      RowUntouchedFromOutside R.code R.env r ms p i A) (standing : WritesStandAtEntry R.code R.env prog r ms p)
    (reached : R.run.Reached (ms p)) (rows : RowsStayLocalIn R.code R.env (ms p))
    (counted : ∀ i, i ≤ p → MemberStands.Good R.code R.env (ms i)) (jp : j < p)
    (step : R.run.StepFrom (ms j) s st (ms (j + 1))) (change_ : w.Transfer (ms j) s st k)
    (now : (w.atNumber k le).At (ms (j + 1))) {y : Strand P} {g : Frame P}
    (found : (ms (j + 1)).strand? w.call.strand = some y) (stack : y.frames = g :: w.below) (mode : y.mode = .run)
    (plain : StorePlain (ms (j + 1)).store) (after : j < e) (last : e < p)
    (deep : ∀ i, j + 1 < i → i ≤ e → FrameReach.Deep (ms i) w.call.strand w.call.depth)
    {vm : ViewMap} (agree : RunsAgree vm R.nodeOf.node r R.val) (waiting : WaitsDeclared R.prog prog vm)
    (opens : OpensOnlyWhereWaiting prog r) (first : FirstRuns R.code R.env ms j (w.call.act.1, k) a₀) (ae : a₀ ≤ e)
    {z : Strand P} {h : Frame P} (running : RunningFrame R.code R.env (ms a₀) w.call.strand z h)
    (act : h.act = (w.call.act.1, k)) (top : z.frames = h :: w.below) {i₀ : Nat}
    (point : R.nodeOf h.point = some (w.call.fn, i₀)) {fn : String} {i : Nat} {f : Fn T K} {b : BodyView T}
    (node : AtNode prog r h.point fn i f b) :
    CallTurns (w.transferred k le (ms (j + 1)).store) prog r ms p j a₀ e := by
  have ap : a₀ ≤ p := Nat.le_trans ae (Nat.le_of_lt last)
  obtain ⟨⟨f₀, _, starts⟩, _⟩ := transfer_delivery le premises.run jp step change_ now
  have starts : BeginsAt R.code R.env (ms j) s st f₀ (ms (j + 1)) (w.transferred k le (ms (j + 1)).store).call.act :=
    starts
  have source := not_supplied premises.run premises.laid premises.paths starts jp ap running act node
  have there := now.transferred found stack mode
  have atFirst : R.run.Reached (ms a₀) := reached.earlier (Realized.run_at.mpr running.1)
    (Realized.run_passes.mpr (premises.run.reaches ap (Nat.le_refl p)))
  refine ⟨premises, untouched, source, reached, rows, ⟨s, st, f₀, starts⟩, first, after, ae, last, there, deep, ?_, counted,
    fun d hd => ⟨(selected_refers hd).1, (selected_refers hd).2 plain⟩, ?_, standing⟩
  · obtain ⟨number, _, old, _, _, _, _, _, _, is, going, _⟩ := change_
    have reserved := (running_allocated (Realized.run_running.mp going)).2
    rw [is] at reserved
    intro d same lt
    have same : d.1 = w.call.act.1 := same
    have lt : d.2 < k := lt
    refine ⟨?_, ?_⟩
    · rw [same, ← number]
      exact lt
    · rw [same]
      exact reserved
  · exact unopened_at (w := w.transferred k le (ms (j + 1)).store) premises agree waiting opens starts jp ap atFirst
      (Realized.run_running.mpr running) act top (fun _ mem => mem) point (Nat.le_of_lt last)

end CallProof
end Kernel
