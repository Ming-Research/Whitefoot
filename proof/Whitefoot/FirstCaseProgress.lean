module

import all Init.Data.Repr
import all Init.Data.ToString.Extra
import all Init.Data.String.Defs
public import Whitefoot.FirstCaseWalk

/-!
# The first case's progress

`FirstCaseProgress` (`FirstCase.lean`) holds of every fair execution of the
first concurrent case that the host never terminates (`firstCaseProgress`).
The kernel's walk of every interleaving under the empty environment
(`FirstCaseWalk.lean`) bounds every sequence of steps under every
environment with every order open, which is one of the walk's or one of the
walk's with the host's termination last (`path_empty`, `WalkSafe.lean`), so
a fair execution from the start reaches a machine where no source has a step
and stays there (`fair_ends_where_bounded`, `FairEnd.lean`). Where the host
never terminates the execution, the steps it took are the walk's, so that
machine passes the walk's test with the phase carried along them
(`walk_final`, `Walk.lean`): the execution ended with status 0, its trace
holds the events of `firstCaseOrder` in order, and the phase is 2. A phase
that has got to 2 names a turn whose state held 1 and a later one whose
state held 2 (`phase_witness`).

The statement does not hold for want of a fair execution: the execution that
gives each turn to the first strand that can step reaches, within 40 turns, a
machine that has ended (the kernel evaluates it, `decide +kernel`), and
`fair_firstSteps` (`FairEnd.lean`) makes it fair; the host never terminates
it, since it takes only steps of strands under the empty environment, each
a step of the walk (`firstCase_fair_exists`).

Every fair execution ends, the host's termination included, so in none does a
context compute for ever (`firstCase_reachesWaits`), and each meets WAIT-2's
premises of progress, on which the runtime's progress promise rests: the first
at every driver count (`boundedComputing_of_reachesWaits`), and the second
because an execution that has ended counts as past every block (`BlocksEnd`).
-/

@[expose] public section


namespace Kernel

/-- The machine the first case reaches in 40 turns, each given to the first
strand that can step, with every order open. -/
def firstCaseFairEnd : Machine SourcePt :=
  firstSteps firstCaseCode firstCaseEnv.unordered 40 (Machine.start firstCaseCode)

/-- That machine has ended. -/
theorem firstCaseFairEnd_ended : firstCaseFairEnd.ended.isSome = true := by
  decide +kernel

/-- The first case has a fair execution from its start with every order
open that the host never terminates: the premise of `FirstCaseProgress` is
met by at least one execution. -/
theorem firstCase_fair_exists :
    ∃ (ms : Nat → Machine SourcePt) (sched : Nat → StepSource),
      ms 0 = Machine.start firstCaseCode ∧ Fair firstCaseCode firstCaseEnv.unordered ms sched ∧
        ∀ n, (ms n).endedByHost = false :=
  ⟨fun n => firstSteps firstCaseCode firstCaseEnv.unordered n (Machine.start firstCaseCode),
    fun n => firstStepper firstCaseCode firstCaseEnv.unordered
      (firstSteps firstCaseCode firstCaseEnv.unordered n (Machine.start firstCaseCode)),
    rfl,
    fair_firstSteps firstCaseCode firstCaseEnv.unordered (Machine.start firstCaseCode) 40
      (final_of_ended firstCaseFairEnd_ended),
    fun n => (checked_parts _ (firstCaseNode_parts _ (walk_reaches firstCase_walk
      (reaches_firstSteps firstCaseCode firstCaseEnv.unordered n (Machine.start firstCaseCode))))).2.2.2⟩

/-- The test at each machine of the walk gives `envFree`. -/
theorem firstCaseNode_free : ∀ x, firstCaseNode x = true → envFree firstCaseCode x = true :=
  fun x hx => (checked_parts x (firstCaseNode_parts x hx)).1

/-- Under every environment with every order open, a sequence of steps of the
first case from its start is one under the empty environment, or one whose
last step is the host's termination. -/
theorem firstCase_path_empty {env : Env} {w : List StepSource} {m : Machine SourcePt}
    (hp : Confluence.Path (stepAt firstCaseCode env.unordered) (Machine.start firstCaseCode) w m) :
    Confluence.Path (stepAt firstCaseCode ({} : Env).unordered) (Machine.start firstCaseCode) w m ∨
      ∃ w' z, w = w' ++ [.terminate] ∧
        Confluence.Path (stepAt firstCaseCode ({} : Env).unordered) (Machine.start firstCaseCode) w' z ∧
        stepAt firstCaseCode env.unordered z .terminate = some m := by
  have h := path_empty firstCase_walk firstCaseNode_free (Confluence.Path.nil _) hp
  simpa only [List.nil_append] using h

/-- A fair execution of the first case under every environment with every
order open reaches a machine at which no source steps and stays there. -/
theorem firstCase_fair_bounded (env : Env) (ms : Nat → Machine SourcePt) (sched : Nat → StepSource)
    (h0 : ms 0 = Machine.start firstCaseCode) (hf : Fair firstCaseCode env.unordered ms sched) :
    ∃ N, Final firstCaseCode env.unordered (ms N) ∧ (∀ n, N ≤ n → ms n = ms N) ∧
      ∀ n, Confluence.Path (stepAt firstCaseCode env.unordered) (ms 0)
        (takenSteps firstCaseCode env.unordered ms sched n) (ms n) := by
  refine fair_ends_where_bounded (firstCaseWalkSteps + 1) (fun w m' hp => ?_) hf
  rw [h0] at hp
  rcases firstCase_path_empty hp with hq | ⟨w', _, hw', hq, _⟩
  · have := walk_bound firstCase_walk hq
    omega
  · have := walk_bound firstCase_walk hq
    subst hw'
    simp only [List.length_append, List.length_singleton]
    omega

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
    rw [ite_eq_left h1]
  · by_cases h2 : p = 1 ∧ firstCaseStateValue m = some 2
    · refine Or.inr (Or.inr ⟨h2.1, ?_, h2.2⟩)
      unfold firstCasePhase
      rw [ite_eq_right h1, ite_eq_left h2]
    · refine Or.inl ?_
      unfold firstCasePhase
      rw [ite_eq_right h1, ite_eq_right h2]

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
every order open, that the host never terminates passes a machine whose
shared state holds 1 and a later one whose state holds 2, then ends with
status 0, its trace holding the events of `firstCaseOrder` in order. -/
theorem firstCaseProgress : FirstCaseProgress := by
  intro env ms sched h0 hf hb
  obtain ⟨N, hfin, hstay, hpaths⟩ := firstCase_fair_bounded env ms sched h0 hf
  have hpe : ∀ n, Confluence.Path (stepAt firstCaseCode ({} : Env).unordered) (ms 0)
      (takenSteps firstCaseCode env.unordered ms sched n) (ms n) := by
    intro n
    have hp := hpaths n
    rw [h0] at hp ⊢
    rcases firstCase_path_empty hp with hq | ⟨_, _, _, _, ht⟩
    · exact hq
    · have hbn := (terminate_shape ht).2.1
      rw [hb n] at hbn
      cases hbn
  have hw := firstCase_walk
  rw [← h0] at hw
  have hfin₀ : Final firstCaseCode ({} : Env).unordered (ms N) :=
    ((walk_safe hw firstCaseNode_parts env).2.1 (ms N) (reaches_iff_path.mpr ⟨_, hpaths N⟩)
      hfin (hb N)).2
  obtain ⟨hend, horder, hphase⟩ := firstCaseEndsWell_progress (walk_final hw (hpe N) hfin₀)
  have hp := phase_witness ms
    (fun n => carryAlong firstCaseCode ({} : Env).unordered firstCasePhase 0 (ms 0)
      (takenSteps firstCaseCode env.unordered ms sched n))
    rfl (fun n => carryAlong_takenSteps_other hpe n) N
  obtain ⟨i, j, hij, hjN, hi, hj⟩ := hp.2.2 hphase
  have hN : ms (N + 1) = ms N := hstay (N + 1) (Nat.le_succ N)
  refine ⟨i, j, N + 1, firstCaseObject, hij, by omega, hi, hj, ?_, ?_⟩
  · rw [hN]
    exact hend
  · rw [hN]
    exact horder

/-- No context computes for ever in a fair execution of the first case under
any environment with every order open, so WAIT-2's first premise of progress
holds of each at every driver count (`boundedComputing_of_reachesWaits`): each
reaches a machine at which no source steps, which has ended, by the host's termination or with
the end the walk tests, and an execution that has ended is settled
from then on (`reachesWaits_of_ended`). So `FirstCaseProgress`, a statement
under `Fair`, is backed by the runtime's progress promise [WAIT-2]. -/
theorem firstCase_reachesWaits (env : Env) (ms : Nat → Machine SourcePt) (sched : Nat → StepSource)
    (h0 : ms 0 = Machine.start firstCaseCode) (hf : Fair firstCaseCode env.unordered ms sched) :
    ReachesWaits env.unordered ms := by
  obtain ⟨N, hfin, _, hpaths⟩ := firstCase_fair_bounded env ms sched h0 hf
  have hp := hpaths N
  rw [h0] at hp
  have hN : (ms N).ended.isSome = true := by
    rcases firstCase_path_empty hp with hq | ⟨_, _, _, _, ht⟩
    · have hr := reaches_iff_path.mpr ⟨_, hq⟩
      have hbN := (checked_parts _ (firstCaseNode_parts _ (walk_reaches firstCase_walk hr))).2.2.2
      have hf₀ := ((walk_safe firstCase_walk firstCaseNode_parts env).2.1 (ms N)
        (reaches_iff_path.mpr ⟨_, hp⟩) hfin hbN).2
      have hend := (firstCaseEndsWell_progress (walk_final firstCase_walk hq hf₀)).1
      simp [hend]
    · exact (terminate_shape ht).1
  exact reachesWaits_of_ended (N := N) hf.1 hN

end Kernel
