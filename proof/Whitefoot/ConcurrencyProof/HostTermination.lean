module

public import Whitefoot.ConcurrencyProof.KeptEnds
public import Whitefoot.ConcurrencyProof.ReorderPairs

/-!
# An execution the host terminates (#2091)

`TerminatedFollowsInOrder` follows from `HostEffectsFollowSharedState`
(`terminatedFollowsInOrder_of`). The termination is the last step of the
execution (`lastTermination`), and the machine it is taken from is one the
host has not terminated, so its history is that of an execution in order,
merged with late host effects and rearranged. That execution has not ended,
since the event of an end would be in both histories (`runningQuiet`). It
takes the same steps where the host terminates it after the host effects it
took (`movedReach`), and there the termination is allowed. The statement stays
open (`open/`) until `HostEffectsFollowSharedState` is proved; block Z (#822)
then writes its theorem from this one.
-/

@[expose] public section


namespace Kernel
namespace HostTermination

open StepCounts StepOrders ReorderItems

variable {C P : Type} [Code C P] {c : C} {env : Env} {a b m n u : Machine P} {src : StepSource} {s : StrandId}
  {k : Nat} {status : Held}

/-! ## The termination as the last step -/

/-- What the host's termination leaves of a machine an execution reaches. -/
theorem terminated_of (reach : Reaches c env (Machine.start c) u) (step : stepAt c env u .terminate = some m) :
    ∃ status, m.trace.toList = u.trace.toList ++ [Event.termination status] ∧ m.shared = u.shared ∧
      m.hostDone = u.hostDone + 1 ∧ m.ends = u.ends + 1 ∧ m.record = u.record ∧ m.objects = u.objects ∧
      m.ended = some [status] := by
  simp only [stepAt] at step
  split at step
  · exact terminated (counted reach).record step
  · cases step

theorem history_terminated (trace : m.trace.toList = u.trace.toList ++ [Event.termination status]) :
    history m.trace = history u.trace ++ [Event.termination status] := by
  unfold history
  rw [trace, List.filter_append]
  rfl

/-- No other step makes the termination's event. -/
theorem others_quiet (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    (no : src ≠ .terminate) : ∀ e ∈ stepEvents m n, ∀ v, e.kind ≠ .hostTermination v := by
  intro e he v kind
  obtain ⟨b, es, rfl, tally, _, _⟩ := stepTally (counted reach).record step no
  obtain ⟨new, trace, effects, _⟩ := tally.events
  rw [stepEvents_append (n := commit b es) trace] at he
  refine tally.own ?_
  rw [← effects]
  refine List.mem_flatMap.mpr ⟨e, he, ?_⟩
  rw [kind]
  exact List.mem_singleton.mpr rfl

/-- An execution that has not ended has made no event that ends it. -/
theorem runningQuiet (reach : Reaches c env (Machine.start c) m) :
    m.ended = none → ∀ e ∈ m.trace.toList, e.ending = false := by
  refine reaches_invariant (fun m : Machine P => m.ended = none → ∀ e ∈ m.trace.toList, e.ending = false)
    ?_ ?_ reach
  · intro _ e he
    obtain ⟨_, _, _, ⟨_, _, _, k | k⟩ | ⟨_, _, _, _, _, k⟩⟩ := Machine.start_event he <;> simp [Event.ending, k]
  · intro m n src reach ih step live e he
    have no : src ≠ .terminate := by
      rintro rfl
      obtain ⟨_, _, _, _, _, _, _, ended⟩ := terminated_of reach step
      rw [ended] at live
      cases live
    rw [trace_step reach step] at he
    rcases List.mem_append.mp he with old | new
    · exact ih (live_of_step step) e old
    · exact ReorderEvents.runningEvents reach step no live e new

/-- An execution that has ended made an event that ends it. -/
theorem endedEvent (reach : Reaches c env (Machine.start c) m) :
    m.ended ≠ none → ∃ e ∈ m.trace.toList, e.ending = true := by
  refine reaches_invariant (fun m : Machine P => m.ended ≠ none → ∃ e ∈ m.trace.toList, e.ending = true)
    ?_ ?_ reach
  · intro ended
    exact absurd rfl ended
  · intro m n src reach _ step ended
    obtain ⟨e, he, ends⟩ := StepKeeps.endingEvent reach step (live_of_step step) ended
    refine ⟨e, ?_, ends⟩
    rw [trace_step reach step]
    exact List.mem_append_right _ he

/-- An execution the host terminated ends with that step, from a machine it
had not terminated. -/
theorem lastTermination (reach : Reaches c env (Machine.start c) m) (over : HostTerminated m) :
    ∃ u, Reaches c env (Machine.start c) u ∧ u.ended = none ∧ ¬ HostTerminated u ∧
      stepAt c env u .terminate = some m := by
  obtain ⟨e, he, status, kind⟩ := over
  rcases reach.last with rfl | ⟨u, src, before, step⟩
  · obtain ⟨_, _, _, ⟨_, _, _, k | k⟩ | ⟨_, _, _, _, _, k⟩⟩ := Machine.start_event he <;>
      (rw [k] at kind; cases kind)
  · have live := live_of_step step
    have quiet : ¬ HostTerminated u := by
      rintro ⟨e, he, status, kind⟩
      have none := runningQuiet before live e he
      simp [Event.ending, kind] at none
    refine ⟨u, before, live, quiet, ?_⟩
    by_cases same : src = .terminate
    · rw [← same]
      exact step
    · rw [trace_step before step] at he
      rcases List.mem_append.mp he with old | new
      · exact absurd ⟨e, old, status, kind⟩ quiet
      · exact absurd kind (others_quiet before step same e new status)

/-! ## The execution with its termination elsewhere -/

theorem rawMoved (c : C) (env : Env) (m : Machine P) (s : StrandId) (k : Nat) (status : Held) :
    stepStrand c (env.terminatedAt k status) m s = stepStrand c env m s := by
  have same : m.exhausted (env.terminatedAt k status) = m.exhausted env := rfl
  unfold stepStrand
  (rw [same]) <;> rfl

/-- A step other than the termination is the same step where the host
terminates the execution after no fewer host effects than it has then taken. -/
theorem movedStep (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    (no : src ≠ .terminate) (room : n.hostDone ≤ k) : stepAt c (env.terminatedAt k status) m src = some n := by
  have record := (counted reach).record
  have turn : ∀ (b : Machine P) (es : List Effect), n = commit b es → Tally src.concerns m b es →
      stepInTurn env m src.concerns es = true → stepInTurn (env.terminatedAt k status) m src.concerns es = true := by
    rintro b es rfl tally given
    refine ReorderPairs.turns.mpr fun x i less => ?_
    have here := ReorderPairs.turns.mp given x i less
    cases x with
    | host =>
      have room : b.hostDone + es.count .host ≤ k := room
      have same := tally.host
      simp only [inTurn, Bool.and_eq_true, Bool.not_eq_true'] at here ⊢
      refine ⟨here.1, ?_⟩
      simp only [terminatesBy, Env.terminatedAt, decide_eq_false_iff_not]
      omega
    | _ => exact here
  cases src with
  | terminate => exact absurd rfl no
  | strand s =>
    simp only [stepAt] at step ⊢
    obtain ⟨b, es, raw⟩ := stepBy_next step
    simp only [stepBy, raw] at step
    split at step
    · rename_i given
      cases step
      have here : stepInTurn (env.terminatedAt k status) m s es = true :=
        turn b es rfl (strandTally record raw) given
      unfold stepBy
      rw [rawMoved, raw]
      dsimp only
      rw [ite_eq_left here]
    · cases step
  | host s =>
    have opened := openOrdersAllowEveryStep C P c env m n (.host s) step
    simp only [stepAt] at step opened ⊢
    split at step
    · rename_i may
      split at opened
      · obtain ⟨b, eq, tally⟩ := produceTally record step
        have may' : m.hostMay (env.terminatedAt k status) = true := may
        rw [ite_eq_left may']
        exact produceStep_of_turn (env := env) rfl rfl (turn b _ eq tally (produced_turn step)) opened
      · cases opened
    · cases step

theorem hostDone_mono (path : Reaches c env a b) : Reaches c env (Machine.start c) a → a.hostDone ≤ b.hostDone := by
  induction path with
  | refl => exact fun _ => Nat.le_refl _
  | step m n b src step _ ih =>
    intro reach
    have counts := (stepCountsFromEvents C P c env m n src reach step).2.1
    have rest := ih (reach.tail step)
    omega

/-- An execution that has not ended is one the host terminates after no fewer
host effects than it took. -/
theorem movedReach (path : Reaches c env a b) : Reaches c env (Machine.start c) a → b.ended = none →
    b.hostDone ≤ k → Reaches c (env.terminatedAt k status) a b := by
  induction path with
  | refl => exact fun _ _ _ => .refl _
  | step m n b src step rest ih =>
    intro reach live room
    have reach' := reach.tail step
    have no : src ≠ .terminate := by
      rintro rfl
      obtain ⟨_, _, _, _, _, _, _, ended⟩ := terminated_of reach step
      have same := reaches_from_ended rest (by rw [ended]; rfl)
      rw [same, ended] at live
      cases live
    exact .step _ _ _ src (movedStep reach step no (Nat.le_trans (hostDone_mono rest reach') room))
      (ih reach' live room)

/-- The host may terminate a machine at the host effects it has taken. -/
theorem terminates_here (c : C) (quiet : NoExhaustion env) (live : m.ended = none) (status : Held) :
    ∃ n, stepAt c (env.terminatedAt m.hostDone status) m .terminate = some n ∧ n.ended = some [status] := by
  obtain ⟨n, made, ended⟩ := KeptEnds.terminate_of (env := env.terminatedAt m.hostDone status) (m := m)
    rfl (Nat.le_refl _)
  have calm : m.exhausted (env.terminatedAt m.hostDone status) = false := not_exhausted quiet m
  have may : m.hostMay (env.terminatedAt m.hostDone status) = true := by simp [Machine.hostMay, live, calm]
  refine ⟨n, ?_, ended⟩
  simp only [stepAt]
  rw [ite_eq_left may]
  exact made

/-! ## Ends in a history -/

theorem host_of_ending {e : Event} (ends : e.ending = true) : e.host = true := by
  unfold Event.ending at ends
  unfold Event.host
  cases kind : e.kind <;> simp_all

theorem ending_of_observed {e e' : Event} (kinds : e'.kind.observed = e.kind.observed) (ends : e.ending = true) :
    e'.ending = true := by
  unfold Event.ending at ends ⊢
  cases kind : e.kind <;> simp [kind] at ends
  all_goals
    rw [kind] at kinds
    cases kind' : e'.kind <;> rw [kind'] at kinds <;> simp_all [EvKind.observed]

/-- Where the history of an execution, merged with more host effects, comes to
that of one that has not ended, it has not ended either. -/
theorem live_of_history {env' : Env} {late merged : List Event} (before : Reaches c env (Machine.start c) u)
    (live : u.ended = none) (reach : Reaches c env' (Machine.start c) m)
    (merge : Merge (history m.trace) late merged) (admits : HostOrderAdmits u merged (history u.trace)) :
    m.ended = none := by
  cases was : m.ended with
  | none => rfl
  | some v =>
    exfalso
    obtain ⟨e, he, ends⟩ := endedEvent reach (by rw [was]; exact Option.some_ne_none v)
    have kept := merge.mem_left e (List.mem_filter.mpr ⟨he, host_of_ending ends⟩)
    obtain ⟨h₁, swaps, same⟩ := admits
    have shown : e.proj ∈ h₁.map Event.proj := by
      rw [same]
      exact List.mem_map.mpr ⟨e, kept, rfl⟩
    obtain ⟨e', he', eq⟩ := List.mem_map.mp shown
    have quiet := runningQuiet before live e' (List.mem_filter.mp (swaps.mem e' he')).1
    rw [ending_of_observed (congrArg Prod.snd eq) ends] at quiet
    cases quiet

end HostTermination

open HostTermination in
theorem terminatedFollowsInOrder_of (hHost : HostEffectsFollowSharedState) : TerminatedFollowsInOrder := by
  intro C P Q _ c env J T m facts handles reach cover over
  obtain ⟨u, before, live, going, step⟩ := lastTermination reach over
  obtain ⟨status, trace, shared, hostDone, ends, _, objects, ended⟩ := terminated_of before step
  have cover' : OrdersCover env u := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := cover
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [← objects]
    exact h₄
  obtain ⟨env', m', late, merged, reordering, reach', hlate, merge, admits⟩ :=
    hHost C P Q c env J T u facts handles before cover' going
  have live' := live_of_history before live reach' merge admits
  have quiet : NoExhaustion env'.inOrder := by
    obtain ⟨⟨_, _, here⟩, _⟩ := facts env m (.refl env) reach
    intro s n
    show env'.exhaust s n = false
    rw [reordering.2.2.2.2.2.1]
    exact here.inexhaustible s n
  have moved := movedReach (k := m'.hostDone) (status := status) reach' (.refl _) live' (Nat.le_refl _)
  obtain ⟨n, step', ended'⟩ := terminates_here c quiet live' status
  obtain ⟨status', trace', _, _, _, _, _, ended''⟩ := terminated_of moved step'
  have same : status' = status := by simpa using (ended''.symm.trans ended')
  subst same
  exact ⟨u, status', env', m', n, late, merged, before, going, step, ended, history_terminated trace, reordering,
    moved, step', ended', history_terminated trace', hlate, merge, admits⟩

end Kernel
