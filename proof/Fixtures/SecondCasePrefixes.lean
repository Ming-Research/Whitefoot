import Fixtures.SecondCaseWalk

/-!
# From the lowered walk to every execution prefix

Use the strand steps of the given execution to advance the walk. In
particular the arrival state at an index is the record of *this* execution
at that index, even when a loop visits the same node several times.
-/

namespace SecondCaseRuns.LoweredWalk
open Kernel OwnFixture ReadyArrivalsProof

variable {env : Env} {m : M} {s : StrandId} {strand : Strand Pt} {f : F}

theorem runningAll_at {test : Strand Pt → F → Bool} (ok : runningAll m test = true)
    (run : RunningFrame secondCaseLowered env m s strand f) : test strand f = true := by
  obtain ⟨_, hend, hst, hpend, hmode, rest, hframes⟩ := run
  have hf : m.strands.find? (·.id == s) = some strand := hst
  unfold runningAll at ok
  rw [hend] at ok
  have h := List.all_eq_true.mp (Bool.or_eq_true_iff.mp ok |>.resolve_left (by decide))
    strand (List.mem_of_find?_eq_some hf)
  rw [hpend, hmode, hframes] at h
  exact h

theorem free (x : M) (h : node x = true) : envFree secondCaseLowered x = true := by
  unfold node at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1

theorem live_empty (hr : Reaches secondCaseLowered env start m) (he : m.ended = none) :
    Reaches secondCaseLowered inputs start m := by
  rcases reaches_empty walked free (reaches_unordered hr) with h | ⟨_, _, ht⟩
  · exact h
  · exact False.elim ((terminate_from ht).not_live he)

theorem live_node (hr : Reaches secondCaseLowered env start m) (he : m.ended = none) :
    node m = true := walk_reaches walked (live_empty hr he)

/-- No host production can occur. A host termination cannot precede a
running frame. The other steps form an execution under the original inputs. -/
theorem has_prefix (hr : Reaches secondCaseLowered env start m) (he : m.ended = none) :
    ∃ prior, Execution secondCaseLowered env (m :: prior) := by
  have key : ∀ {x y : M}, Reaches secondCaseLowered env x y →
      Reaches secondCaseLowered env start x → (∃ l, Execution secondCaseLowered env (x :: l)) →
      y.ended = none → ∃ l, Execution secondCaseLowered env (y :: l) := by
    intro x y h
    induction h with
    | refl x => exact fun _ ex _ => ex
    | step x z y src hs rest ih =>
      intro hx ex hy
      cases src with
      | strand id =>
        obtain ⟨l, hl⟩ := ex
        exact ih (hx.tail hs) ⟨x :: l, ⟨id, hs⟩, hl⟩ hy
      | host id =>
        have hx' := ended_of_produce hs
        have hfree := free x (live_node hx hx')
        simp only [stepAt] at hs
        rw [produceStep_none (readsEnv_free hfree id) hx'] at hs
        split at hs <;> cases hs
      | terminate =>
        have eq : y = z := reaches_from_ended rest (terminate_from hs).ended
        subst y
        exact False.elim ((terminate_from hs).not_live hy)
  exact key hr (.refl _) ⟨[], rfl⟩ he

/-- The conjunction in a snapshot can never recover after a failed
check. Follow any successor to a leaf, where the walk requires it. -/
private theorem walk_good {n : Nat} {k : Snapshot}
    (hw : walk secondCaseLowered inputs node advance leaf n k m = true) : k.ok = true := by
  induction n generalizing k m with
  | zero => rw [walk_zero] at hw; cases hw
  | succ n ih =>
    rw [walk_succ] at hw
    have h := (Bool.and_eq_true_iff.mp hw).2
    cases hx : nextMachines secondCaseLowered inputs m with
    | nil =>
      rw [hx] at h
      change leaf k m = true at h
      unfold leaf at h
      simp only [Bool.and_eq_true] at h
      exact h.1.1.1
    | cons x xs =>
      rw [hx] at h
      have hx' : walk secondCaseLowered inputs node advance leaf n (advance k x) x = true :=
        (Bool.and_eq_true_iff.mp h).1
      have good := ih hx'
      exact (Bool.and_eq_true_iff.mp good).1

private theorem snapshot_at {ms : List M} (ex : Execution secondCaseLowered env ms) :
    ∀ i x, (fromStart ms)[i]? = some x →
    ∃ n k, walk secondCaseLowered inputs node advance leaf n k x = true ∧
      k.current = x ∧ (arrivalRecords reading.joinOf reading.preds (fromStart ms))[i]? = some k.records ∧
      (k.ok = true → runningAll x (checkFrame x k.records k.wits) = true)
  | 0, x, hx => by
    rw [(execution_steps ex).1] at hx
    cases hx
    exact ⟨128, initial, walked, rfl, arrivalRecords_zero (execution_steps ex).1,
      fun h => (Bool.and_eq_true_iff.mp h).2⟩
  | i + 1, y, hy => by
    obtain ⟨x, hx⟩ := prev_some hy
    obtain ⟨id, hs⟩ := (execution_steps ex).2 i x y hx hy
    obtain ⟨n, k, hw, hc, hr, _⟩ := snapshot_at ex i x hx
    cases n with
    | zero => rw [walk_zero] at hw; cases hw
    | succ n =>
      have hfree := free x (live_node (execution_reaches ex i x hx) (running_of_step hs))
      have hs' := stepBy_empty (readsEnv_free hfree id) (stepBy_open hs)
      refine ⟨n, advance k y, walk_step (s := .strand id) hw hs', rfl, ?_,
        fun h => (Bool.and_eq_true_iff.mp h).2⟩
      rw [arrivalRecords_succ hx hy hr]
      unfold advance
      rw [hc]
      rfl

theorem arrival {prior : List M} (run : RunningFrame secondCaseLowered env m s strand f)
    (ex : Execution secondCaseLowered env (m :: prior)) :
    ∃ st a, reading.aligned some secondCaseStateAt m s f prior = some (f.point.1, f.point.2, st, a) ∧
      Covers secondCaseStateSetting st a ∧ checkQuestions m f st a = true := by
  obtain ⟨_, k, hw, _, records, ok⟩ := snapshot_at ex prior.length m (fromStart_last m prior)
  have h := runningAll_at (ok (walk_good hw)) run
  have hf : m.strands.find? (·.id == s) = some strand := run.2.2.1
  have hid : strand.id = s := by simpa using List.find?_some hf
  unfold checkFrame at h
  rw [hid] at h
  split at h
  · rename_i st a p w hs ha _ _
    obtain ⟨hc, hq⟩ := Bool.and_eq_true_iff.mp h
    refine ⟨st, a, ?_, checkCovers_covers (List.isEmpty_iff.mp hc) rfl rfl, hq⟩
    simp [ArrivalReading.aligned, hs, records, ha]
  · cases h

theorem covered (env : Env) :
    RunningCovered reading secondCaseLowered env some secondCaseStateAt := by
  intro m s strand f run
  refine ⟨has_prefix run.1 run.2.1, ?_⟩
  intro prior ex
  obtain ⟨st, a, ha, hc, _⟩ := arrival run ex
  rw [ha]
  exact hc

end SecondCaseRuns.LoweredWalk
