module

public import Whitefoot.SafetyProof.RowDeliveries
public import Whitefoot.SafetyProof.SelectedLanding
public import Whitefoot.CallProof.MemberTrace

/-! # Delivery on a selected history

The valuation witnessing the source of a step may depend on how
execution reached it. Only earlier steps need completed ownership
inputs. The last edge fixes the source even when several sources
can produce the same machine.
-/

@[expose] public section


namespace Kernel.RowPlaces

open ReadyArrivalsProof

variable {C P T : Type} [Code C P] {c : C} {env : Env} {z : Machine P}

private theorem selectEdge {u v : Machine P} {src : StepSource}
    (reach : Reaches c env (Machine.start c) u) (move : stepAt c env u src = some v) :
    ∃ ms ss i, SelectedPrefix c env ms ss (i+1) ∧ ms i = u ∧ ss i = src ∧ ms (i+1) = v := by
  obtain ⟨ms, p, i, run, _, lt, before, after⟩ := CallProof.path_through reach move (.refl _)
  obtain ⟨ss, path⟩ := SelectedPrefix.select run
  refine ⟨ms, fun j => if j = i then src else ss j, i, ⟨path.start, ?_⟩, before, ite_eq_left rfl, after⟩
  intro j hj
  split
  · subst j
    rw [before, after]
    exact move
  · exact path.taken j (Nat.lt_of_lt_of_le hj lt)

variable [PointReading P] [DecidableEq T] {Q : Realized C P T}
  {table : TypeTable} {number : T → Nat} {valid : T → Prop} {decision : T}

/-- InputsOn is required only up to the source. A host production
needs no current row. A strand edge uses the same valuation for the
node and its environment values. -/
def SelectedSources (Q : Realized C P T) (z : Machine P) : Prop :=
  ∀ ms ss i, SelectedPrefix Q.code Q.env ms ss (i+1) →
    Reaches Q.code Q.env (ms (i+1)) z →
    ∃ val : Machine P → Frame P → Valuation,
      ({ Q with val := val } : Realized C P T).InputsOn ms ss i ∧
      (∀ s, ss i = .strand s →
        RowsRealizeAt Q.code Q.env Q.tc Q.pr Q.prog Q.nodeOf val (ms i) ∧
        HostValuesFitAt Q.code Q.env Q.tc Q.pr Q.prog Q.nodeOf val (ms i))

theorem selectedDeliveries (agree : HandleTypeAgreement Q.tc table number valid decision)
    (sources : SelectedSources Q z) : CopiesUnnamed.Deliveries Q.code Q.env z := by
  constructor
  · intro u st f callers store es ctl taken mem mode pending frames row
    obtain ⟨reach, v, step, suffix⟩ := taken
    have move : stepAt Q.code Q.env u (.strand st.id) = some v := step
    obtain ⟨ms, ss, i, path, rfl, source, rfl⟩ := selectEdge reach move
    obtain ⟨val, earlier, current⟩ := sources ms ss i path suffix
    obtain ⟨rows, host⟩ := current st.id source
    have look := strand?_of_nodup (strandIds_nodup reach) mem
    have live : st.completed = false := by
      apply Bool.eq_false_iff.mpr
      intro done
      rw [stepBy_completed Q.code Q.env (ms i) st.id ⟨st, look, done⟩] at step
      cases step
    have run : OrderedFrame Q.code Q.env (ms i) st.id st f :=
      ⟨⟨reach, running_of_stepAt move, look, pending, mode, callers, frames⟩,
        earlier.free.noneTaken reach⟩
    exact (orderedDelivery (R := { Q with val := val }) agree earlier.checks.calls
      rows host run live row).2
  · intro u v st k dest writes next reach move suffix look mode
    obtain ⟨ms, ss, i, path, rfl, _, rfl⟩ := selectEdge reach move
    obtain ⟨_, earlier, _⟩ := sources ms ss i path suffix
    have arrived := earlier.arrived (Nat.le_refl i)
    exact (HostCalls.supplied_waiting arrived.1 arrived.2.2.1
      (List.mem_of_find?_eq_some look) mode (fun _ prior => .inl prior)).1

end Kernel.RowPlaces
