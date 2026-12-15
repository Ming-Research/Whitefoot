import Whitefoot.FirstCaseWalk

/-!
# The first case's progress

`FirstCaseProgress` (`FirstCase.lean`) holds of every fair execution of the
first concurrent case (`firstCaseProgress`). The kernel's walk of every
interleaving (`FirstCaseWalk.lean`) is true under every environment with
every order open, so a fair execution from the start reaches a machine where
no strand has a step and stays there, which passes the walk's test with the
phase carried along the steps the execution took (`walk_fair`, `Walk.lean`):
the execution ended with status 0, its trace holds the events of
`firstCaseOrder` in order, and the phase is 2. A phase that has got to 2
names a turn whose state held 1 and a later one whose state held 2
(`phase_witness`).

The statement does not hold for want of a fair execution: the execution that
gives each turn to the first strand that can step reaches, within 40 turns, a
machine at which no strand steps (the kernel evaluates it, `decide +kernel`),
and `fair_firstSteps` (`FairEnd.lean`) makes it fair (`firstCase_fair_exists`).

Every fair execution ends, so each meets WAIT-2's premise of progress
(`firstCase_reachesWaits`), on which the runtime's progress promise rests.
-/

namespace Kernel

/-- The machine the first case reaches in 40 turns, each given to the first
strand that can step, with every order open. -/
def firstCaseFairEnd : Machine SourcePt :=
  firstSteps firstCaseCode firstCaseEnv.unordered 40 (Machine.start firstCaseCode)

/-- No strand of that machine steps. -/
theorem firstCaseFairEnd_final :
    (firstCaseFairEnd.strands.all fun st =>
      (stepBy firstCaseCode firstCaseEnv.unordered firstCaseFairEnd st.id).isNone) = true := by
  decide +kernel

/-- The first case has a fair execution from its start with every order
open: the premise of `FirstCaseProgress` is met by at least one execution. -/
theorem firstCase_fair_exists :
    ∃ (ms : Nat → Machine SourcePt) (sched : Nat → StrandId),
      ms 0 = Machine.start firstCaseCode ∧ Fair firstCaseCode firstCaseEnv.unordered ms sched :=
  ⟨fun n => firstSteps firstCaseCode firstCaseEnv.unordered n (Machine.start firstCaseCode),
    fun n => firstStepper firstCaseCode firstCaseEnv.unordered
      (firstSteps firstCaseCode firstCaseEnv.unordered n (Machine.start firstCaseCode)),
    rfl,
    fair_firstSteps firstCaseCode firstCaseEnv.unordered (Machine.start firstCaseCode) 40
      (final_of_all_isNone firstCaseFairEnd_final)⟩

/-- A state that holds the `u64` `k` holds it in the store. -/
theorem stateHolds_of_value {m : Machine SourcePt} {k : Int}
    (h : firstCaseStateValue m = some k) : StateHolds m firstCaseObject k := by
  unfold firstCaseStateValue at h
  unfold StateHolds
  split at h <;> simp_all

/-- The phase stays, or moves from 0 to 1 where the state holds 1, or from 1
to 2 where it holds 2. -/
theorem firstCasePhase_cases (p : Nat) (m : Machine SourcePt) :
    firstCasePhase p m = p ∨
      (p = 0 ∧ firstCasePhase p m = 1 ∧ firstCaseStateValue m = some 1) ∨
      (p = 1 ∧ firstCasePhase p m = 2 ∧ firstCaseStateValue m = some 2) := by
  by_cases h1 : p = 0 ∧ firstCaseStateValue m = some 1
  · refine Or.inr (Or.inl ⟨h1.1, ?_, h1.2⟩)
    unfold firstCasePhase
    rw [if_pos h1]
  · by_cases h2 : p = 1 ∧ firstCaseStateValue m = some 2
    · refine Or.inr (Or.inr ⟨h2.1, ?_, h2.2⟩)
      unfold firstCasePhase
      rw [if_neg h1, if_pos h2]
    · refine Or.inl ?_
      unfold firstCasePhase
      rw [if_neg h1, if_neg h2]

/-- A phase that starts at 0 and at each turn stays or is carried by
`firstCasePhase` to that turn's machine is at most 2; once it is 1, some turn
so far has the state holding 1, and once it is 2, some turn so far has it
holding 1 and a later one 2. -/
theorem phase_witness (ms : Nat → Machine SourcePt) (p : Nat → Nat) (h0 : p 0 = 0)
    (hs : ∀ n, p (n + 1) = p n ∨ p (n + 1) = firstCasePhase (p n) (ms (n + 1))) :
    ∀ n, p n ≤ 2 ∧ (1 ≤ p n → ∃ i, i ≤ n ∧ StateHolds (ms i) firstCaseObject 1) ∧
      (p n = 2 → ∃ i j, i < j ∧ j ≤ n ∧ StateHolds (ms i) firstCaseObject 1 ∧
        StateHolds (ms j) firstCaseObject 2)
  | 0 => by
    rw [h0]
    exact ⟨by decide, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  | n + 1 => by
    obtain ⟨hle, h1, h2⟩ := phase_witness ms p h0 hs n
    have keep : p (n + 1) = p n → p (n + 1) ≤ 2 ∧
        (1 ≤ p (n + 1) → ∃ i, i ≤ n + 1 ∧ StateHolds (ms i) firstCaseObject 1) ∧
        (p (n + 1) = 2 → ∃ i j, i < j ∧ j ≤ n + 1 ∧ StateHolds (ms i) firstCaseObject 1 ∧
          StateHolds (ms j) firstCaseObject 2) := by
      intro he
      rw [he]
      refine ⟨hle, fun h => ?_, fun h => ?_⟩
      · obtain ⟨i, hi, hsi⟩ := h1 h
        exact ⟨i, by omega, hsi⟩
      · obtain ⟨i, j, hij, hj, hsi, hsj⟩ := h2 h
        exact ⟨i, j, hij, by omega, hsi, hsj⟩
    rcases hs n with he | he
    · exact keep he
    · rcases firstCasePhase_cases (p n) (ms (n + 1)) with hc | ⟨hp, hc, hv⟩ | ⟨hp, hc, hv⟩
      · exact keep (he.trans hc)
      · rw [he, hc]
        exact ⟨by decide, fun _ => ⟨n + 1, Nat.le_refl _, stateHolds_of_value hv⟩,
          fun h => absurd h (by decide)⟩
      · rw [he, hc]
        obtain ⟨i, hi, hsi⟩ := h1 (by omega)
        exact ⟨by decide, fun _ => ⟨i, by omega, hsi⟩,
          fun _ => ⟨i, n + 1, by omega, Nat.le_refl _, hsi, stateHolds_of_value hv⟩⟩

/-- Every fair execution of the first case, under every environment with
every order open, passes a machine whose shared state holds 1 and a later
one whose state holds 2, then ends with status 0, its trace holding the
events of `firstCaseOrder` in order. -/
theorem firstCaseProgress : FirstCaseProgress := by
  intro env ms sched h0 hf
  have hw := firstCase_walk_every env
  rw [← h0] at hw
  obtain ⟨N, _, hstay, hleaf⟩ := walk_fair hw hf
  obtain ⟨hend, horder, hphase⟩ := firstCaseEndsWell_progress hleaf
  obtain ⟨hstep, _⟩ := hf
  have hp := phase_witness ms
    (fun n => carryAlong firstCaseCode env.unordered firstCasePhase 0 (ms 0)
      (takenSteps firstCaseCode env.unordered ms sched n))
    rfl (fun n => carryAlong_takenSteps_succ hstep n) N
  obtain ⟨i, j, hij, hjN, hi, hj⟩ := hp.2.2 hphase
  have hN : ms (N + 1) = ms N := hstay (N + 1) (Nat.le_succ N)
  refine ⟨i, j, N + 1, firstCaseObject, hij, by omega, hi, hj, ?_, ?_⟩
  · rw [hN]
    exact hend
  · rw [hN]
    exact horder

/-- WAIT-2's premise of progress holds of every fair execution of the first
case under every environment with every order open: each ends
(`firstCaseProgress`), and an execution that has ended meets the premise
from then on (`reachesWaits_of_ended`). So `FirstCaseProgress`, a statement
under `Fair`, is backed by the runtime's progress promise [WAIT-2]. -/
theorem firstCase_reachesWaits (env : Env) (ms : Nat → Machine SourcePt) (sched : Nat → StrandId)
    (h0 : ms 0 = Machine.start firstCaseCode) (hf : Fair firstCaseCode env.unordered ms sched) :
    ReachesWaits env.unordered ms := by
  obtain ⟨_, _, n, _, _, _, _, _, hend, _⟩ := firstCaseProgress env ms sched h0 hf
  obtain ⟨hstep, _⟩ := hf
  exact reachesWaits_of_ended (N := n) hstep (by simp [hend])

end Kernel
