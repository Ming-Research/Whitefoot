module

public import Whitefoot.OverlapCaseWalk
public import Whitefoot.ConcurrencyProof.MemberRestrict
public import Whitefoot.ConcurrencyProof.FrameStep

/-!
# The first case of automatic overlap: what its executions do

The walks of `OverlapCaseWalk.lean` prove seven statements of
`OverlapCase.lean` about the executions of the case's code with its site,
under every environment with every order open, whether it takes the site or
not.

- Every environment chooses at the case's one site as the choice that
  overlaps nothing does or as the one that takes the site, so one of the two
  walks, under an environment that names no termination, is true under it
  (`overlapCase_walk_every`), and `walk_safe_choice` turns it into the
  absence of a stuck strand, the test where no strand has a step at every
  end the host did not make (`overlapCase_final`), an end reachable from
  every machine, and the walk's machines and the host's terminations of them
  as the machines every execution reaches. `walk_safe` carries the walk of
  the source executed in order to every environment alike
  (`overlapCase_plain_final`).
- An execution of either code that ends, and that the host did not end,
  shows that its environment does not terminate before the end
  (`overlapCase_notTerminates`, `overlapCase_plain_notTerminates`); under
  such an environment the walks' executions are executions, so each code has
  one that ends alike the in-order end (`overlapCase_ends_normal`,
  `overlapCase_plain_ends_normal`).
- `OverlapCaseSafe`: a race in a walked machine's trace would be a race in
  the trace of an end reached from it (`prefix_of_reaches`,
  `race_of_prefix`), which the check by events would find
  (`racesE_of_races`), and the host's termination adds no access
  (`race_of_push`), as in `firstCaseSafe`.
- `OverlapCaseKeepsInOrder`, `OverlapCaseKeepsInOrderOneCode`: two ends each
  alike the in-order end are alike each other (`endsAlike_alike`).
- `OverlapCaseHostHistory`: a walked machine that has not ended has no host
  event, as the start of the source in order; one that has has the end and
  history of the in-order end, which an execution of the source in order
  reaches; the host's termination of a walked machine, which has taken no
  host effect and holds no host event, ends the start of the source in order
  alike (`terminateStep_alike`).
- `OverlapCaseOverlapShows`: the kernel's search under the choice that takes
  the site (`overlapCase_reaches_rightBeforeLeft`, `anyWithin_reaches`), and
  the walk of the source in order, which tests at each machine that `left`
  and `right` do not hold 0 and 5; the host's termination keeps the store
  (`terminate_shape`).
-/

@[expose] public section


namespace Kernel

/-- Under every environment, the walk of the case's code under the choice
that environment makes at the site, by an environment that names no
termination, is true. -/
theorem overlapCase_walk_every (env : Env) :
    ∃ e₀ : Env, e₀.inputs.termination = none ∧ env.overlap [] 0 = e₀.overlap [] 0 ∧
      walk overlapCaseCode e₀.unordered (overlapCaseNode e₀) (fun _ _ => ()) overlapCaseLeaf
        overlapCaseWalkSteps () (Machine.start overlapCaseCode) = true := by
  have key : ∀ b, env.overlap [] 0 = b → ∃ e₀ : Env, e₀.inputs.termination = none ∧
      env.overlap [] 0 = e₀.overlap [] 0 ∧
      walk overlapCaseCode e₀.unordered (overlapCaseNode e₀) (fun _ _ => ()) overlapCaseLeaf
        overlapCaseWalkSteps () (Machine.start overlapCaseCode) = true := by
    intro b hb
    cases b with
    | false => exact ⟨{}, rfl, hb, overlapCase_walk_inOrder⟩
    | true => exact ⟨overlapTaken, rfl, hb, overlapCase_walk_taken⟩
  exact key _ rfl

section Walked

variable {env e₀ : Env}

/-- Where `env` and `e₀` choose alike at the site, each strand of a machine
of the walk under `e₀` steps alike under both. -/
theorem overlapCase_same (hk : env.overlap [] 0 = e₀.overlap [] 0) :
    ∀ x, overlapCaseNode e₀ x = true → ∀ s,
      stepStrand overlapCaseCode env.unordered x s = stepStrand overlapCaseCode e₀.unordered x s := by
  intro x hx s
  obtain ⟨hin, _, _, hch⟩ := overlapCaseNode_parts x hx
  exact stepStrand_choice (readsInputs_of_inputFree hin s) (agree_of_choiceAt hch hk s)

/-- The host produces no outcome at a machine of the walk under `e₀` that has
not ended. -/
theorem overlapCase_prod :
    ∀ x, overlapCaseNode e₀ x = true → x.ended = none → ∀ (env' : Env) s,
      produceStep env' x s = none := by
  intro x hx he env' s
  exact produceStep_noInput (readsInputs_of_inputFree (overlapCaseNode_parts x hx).1 s) he

/-- Each strand of a machine of the walk of the source in order steps alike
under every environment with every order open. -/
theorem overlapCase_plain_same :
    ∀ x, overlapCasePlainNode x = true → ∀ s,
      stepStrand overlapCasePlainCode env.unordered x s =
        stepStrand overlapCasePlainCode ({} : Env).unordered x s :=
  fun x hx s => stepStrand_envFree (checked_parts x (overlapCasePlainNode_parts x hx)).1 s

/-- The host produces no outcome at a machine of the walk of the source in
order that has not ended. -/
theorem overlapCase_plain_prod :
    ∀ x, overlapCasePlainNode x = true → x.ended = none → ∀ (env' : Env) s,
      produceStep env' x s = none :=
  fun x hx he _ s => produceStep_none (readsEnv_free (checked_parts x (overlapCasePlainNode_parts x hx)).1 s) he

end Walked

/-- Every end of the case's code that the host did not make, under every
environment, passes the test where no strand has a step. -/
theorem overlapCase_final {env : Env} {m : Machine SourcePt}
    (hr : Reaches overlapCaseCode env.unordered (Machine.start overlapCaseCode) m)
    (hf : Final overlapCaseCode env.unordered m) (hb : m.endedByHost = false) :
    m.ended = some [(.owned (exitStatusValue 0))] ∧ racesE m.trace.toList = false ∧
      endsAlike overlapCaseInOrderEnd m = true ∧ membersCompleteTest m = true := by
  obtain ⟨e₀, h0, hk, hw⟩ := overlapCase_walk_every env
  obtain ⟨hr₀, hf₀⟩ := (walk_safe_choice hw overlapCaseNode_parts h0 env hk).2.1 m hr hf hb
  obtain ⟨w, hp⟩ := reaches_iff_path.mp hr₀
  exact overlapCaseLeaf_parts (walk_final hw hp hf₀)

/-- Every end of the source executed in order that the host did not make,
under every environment, has status 0 and is alike the in-order end. -/
theorem overlapCase_plain_final {env : Env} {m : Machine SourcePt}
    (hr : Reaches overlapCasePlainCode env.unordered (Machine.start overlapCasePlainCode) m)
    (hf : Final overlapCasePlainCode env.unordered m) (hb : m.endedByHost = false) :
    m.ended = some [(.owned (exitStatusValue 0))] ∧ endsAlike overlapCaseInOrderEnd m = true := by
  obtain ⟨hr₀, hf₀⟩ := (walk_safe overlapCase_walk_plain overlapCasePlainNode_parts env).2.1 m hr hf hb
  obtain ⟨w, hp⟩ := reaches_iff_path.mp hr₀
  exact overlapCasePlainLeaf_parts (walk_final overlapCase_walk_plain hp hf₀)

/-- An execution of the case's code that ends, and that the host did not
end, shows that its environment does not terminate at the first place of the
order of host effects. -/
theorem overlapCase_notTerminates {env : Env} {m : Machine SourcePt}
    (hr : Reaches overlapCaseCode env.unordered (Machine.start overlapCaseCode) m)
    (hend : m.ended.isSome = true) (hb : m.endedByHost = false) : terminatesBy env 0 = false := by
  obtain ⟨e₀, h0, hk, hw⟩ := overlapCase_walk_every env
  exact notTerminates_of_end h0 hw (overlapCase_same hk) (fun _ hx => overlapCaseNode_host hx)
    overlapCase_prod rfl hr hend hb

/-- The same of the source executed in order. -/
theorem overlapCase_plain_notTerminates {env : Env} {m : Machine SourcePt}
    (hr : Reaches overlapCasePlainCode env.unordered (Machine.start overlapCasePlainCode) m)
    (hend : m.ended.isSome = true) (hb : m.endedByHost = false) : terminatesBy env 0 = false :=
  notTerminates_of_end (e₀ := ({} : Env)) rfl overlapCase_walk_plain overlapCase_plain_same
    (fun _ hx => overlapCasePlainNode_host hx) overlapCase_plain_prod rfl hr hend hb

/-- Under an environment that does not terminate at the first place of the
order of host effects, some execution of the case's code ends alike the
in-order end. -/
theorem overlapCase_ends_normal {env : Env} (hterm : terminatesBy env 0 = false) :
    ∃ m, Reaches overlapCaseCode env.unordered (Machine.start overlapCaseCode) m ∧
      Final overlapCaseCode env.unordered m ∧ endsAlike overlapCaseInOrderEnd m = true := by
  obtain ⟨e₀, h0, hk, hw⟩ := overlapCase_walk_every env
  obtain ⟨m, hr₀, hf₀⟩ := walk_ends hw (Reaches.refl _)
  obtain ⟨w, hp⟩ := reaches_iff_path.mp hr₀
  have hl := overlapCaseLeaf_parts (walk_final hw hp hf₀)
  exact ⟨m, reaches_lift h0 hw (overlapCase_same hk) (fun _ hx => overlapCaseNode_host hx)
    overlapCase_prod hterm (Reaches.refl _) hr₀, final_of_ended (by simp [hl.1]), hl.2.2.1⟩

/-- The same of the source executed in order. -/
theorem overlapCase_plain_ends_normal {env : Env} (hterm : terminatesBy env 0 = false) :
    ∃ m, Reaches overlapCasePlainCode env.unordered (Machine.start overlapCasePlainCode) m ∧
      Final overlapCasePlainCode env.unordered m ∧ endsAlike overlapCaseInOrderEnd m = true := by
  obtain ⟨m, hr₀, hf₀⟩ := walk_ends overlapCase_walk_plain (Reaches.refl _)
  obtain ⟨w, hp⟩ := reaches_iff_path.mp hr₀
  have hl := overlapCasePlainLeaf_parts (walk_final overlapCase_walk_plain hp hf₀)
  exact ⟨m, reaches_lift (e₀ := ({} : Env)) rfl overlapCase_walk_plain overlapCase_plain_same
    (fun _ hx => overlapCasePlainNode_host hx) overlapCase_plain_prod hterm (Reaches.refl _) hr₀,
    final_of_ended (by simp [hl.1]), hl.2⟩

/-- No machine the walk under `e₀` reaches has a race in its trace. -/
theorem overlapCase_walk_no_race {e₀ : Env} {x : Machine SourcePt}
    (hw : walk overlapCaseCode e₀.unordered (overlapCaseNode e₀) (fun _ _ => ()) overlapCaseLeaf
      overlapCaseWalkSteps () (Machine.start overlapCaseCode) = true)
    (hx : Reaches overlapCaseCode e₀.unordered (Machine.start overlapCaseCode) x) : ¬ Race x.trace := by
  intro hrace
  obtain ⟨n, hxn, hfn⟩ := walk_ends hw hx
  obtain ⟨u, hu⟩ := reaches_iff_path.mp hx
  obtain ⟨v, hv⟩ := reaches_iff_path.mp hxn
  have hclean := (overlapCaseLeaf_parts (walk_final hw (Confluence.Path.append hu hv) hfn)).2.1
  have hn : Race n.trace := race_of_prefix hrace (prefix_of_reaches hx hxn)
  have := racesE_of_races hn
  rw [hclean] at this
  cases this

theorem overlapCaseSafe : OverlapCaseSafe := by
  intro env
  obtain ⟨e₀, h0, hk, hw⟩ := overlapCase_walk_every env
  obtain ⟨hstuck, _, reach, hends⟩ := walk_safe_choice hw overlapCaseNode_parts h0 env hk
  refine ⟨fun m hr => ⟨hstuck m hr, fun hrace => ?_⟩, hends⟩
  rcases reach m hr with hm | ⟨x, hx, ht⟩
  · exact overlapCase_walk_no_race hw hm hrace
  · obtain ⟨_, _, _, _, v, hv⟩ := terminate_shape ht
    rcases hv with hv | hv
    · rw [hv] at hrace
      exact overlapCase_walk_no_race hw hx (race_of_push hrace fun _ h => by cases h)
    · rw [hv] at hrace
      exact overlapCase_walk_no_race hw hx hrace

theorem overlapCaseEnds : OverlapCaseEnds := by
  intro env m hr hf hb
  exact (overlapCase_final hr hf hb).1

theorem overlapCaseKeepsInOrder : OverlapCaseKeepsInOrder := by
  intro env
  refine ⟨fun m hr hf hb => ?_, fun m₀ hr₀ hf₀ hb₀ => ?_⟩
  · have hl := overlapCase_final hr hf hb
    obtain ⟨m₀, hr₀, hf₀, ha₀⟩ :=
      overlapCase_plain_ends_normal (overlapCase_notTerminates hr (by simp [hl.1]) hb)
    exact ⟨m₀, hr₀, hf₀, endsAlike_alike hl.2.2.1 ha₀⟩
  · have hl := overlapCase_plain_final hr₀ hf₀ hb₀
    obtain ⟨m, hr, hf, ha⟩ :=
      overlapCase_ends_normal (overlapCase_plain_notTerminates hr₀ (by simp [hl.1]) hb₀)
    exact ⟨m, hr, hf, endsAlike_alike ha hl.2⟩

theorem overlapCaseKeepsInOrderOneCode : OverlapCaseKeepsInOrderOneCode := by
  intro env
  refine ⟨fun m hr hf hb => ?_, fun m₀ hr₀ hf₀ hb₀ => ?_⟩
  · have hl := overlapCase_final hr hf hb
    -- The choice that overlaps nothing keeps the environment's inputs, its
    -- termination among them.
    have hterm := overlapCase_notTerminates hr (by simp [hl.1]) hb
    obtain ⟨m₀, hr₀, hf₀, ha₀⟩ := overlapCase_ends_normal (env := env.inOrder) hterm
    exact ⟨m₀, hr₀, hf₀, endsAlike_alike hl.2.2.1 ha₀⟩
  · have hl := overlapCase_final hr₀ hf₀ hb₀
    have hterm := overlapCase_notTerminates hr₀ (by simp [hl.1]) hb₀
    obtain ⟨m, hr, hf, ha⟩ := overlapCase_ends_normal (env := env) hterm
    exact ⟨m, hr, hf, endsAlike_alike ha hl.2.2.1⟩

theorem overlapCaseHostHistory : OverlapCaseHostHistory := by
  intro env m hr
  obtain ⟨e₀, h0, hk, hw⟩ := overlapCase_walk_every env
  rcases (walk_safe_choice hw overlapCaseNode_parts h0 env hk).2.2.1 m hr with hm | ⟨x, hx, ht⟩
  · have hn := walk_reaches hw hm
    cases he : m.ended with
    | none =>
      refine ⟨Machine.start overlapCasePlainCode, Reaches.refl _, rfl, ?_⟩
      rw [overlapCaseHistoryAlike_none (overlapCaseNode_history hn) he]
      rfl
    | some v =>
      have hb := overlapCaseNode_byHost hn
      have hl := overlapCase_final hr (final_of_ended (by simp [he])) hb
      obtain ⟨m₀, hr₀, _, ha₀⟩ :=
        overlapCase_plain_ends_normal (overlapCase_notTerminates hr (by simp [he]) hb)
      obtain ⟨_, he', hh'⟩ := endsAlike_alike ha₀ hl.2.2.1
      exact ⟨m₀, hr₀, he'.trans he, hh'⟩
  · have hn := walk_reaches hw hx
    simp only [stepAt] at ht
    split at ht
    · rename_i hmay
      have hxe : x.ended = none := by
        simp only [Machine.hostMay, Bool.and_eq_true, Option.isNone_iff_eq_none] at hmay
        exact hmay.1
      have hrec : x.record = (Machine.start overlapCasePlainCode : Machine SourcePt).record :=
        (FrameStep.inv_reaches hx (FrameStep.inv_start overlapCaseCode)).record
      obtain ⟨m', ht', hend, hhist⟩ := terminateStep_alike (y := Machine.start overlapCasePlainCode) ht
        (hostAtEnd_done (overlapCaseNode_host hn) hxe) rfl hrec
        (overlapCaseHistoryAlike_none (overlapCaseNode_history hn) hxe) rfl
      have hmay' : (Machine.start overlapCasePlainCode : Machine SourcePt).hostMay env.unordered = true := by
        simp [Machine.hostMay, exhausted_unordered, Machine.start, Machine.startAt]
      refine ⟨m', Reaches.step _ m' m' .terminate ?_ (Reaches.refl _), hend, by rw [hhist]⟩
      simp [stepAt, hmay', ht']
    · cases ht

theorem overlapCaseMembersReturn : OverlapCaseMembersReturn := by
  intro env m hr hf hb
  exact membersComplete_of_test (overlapCase_final hr hf hb).2.2.2

theorem overlapCaseOverlapShows : OverlapCaseOverlapShows := by
  refine ⟨?_, fun env m hr => ?_⟩
  · obtain ⟨m, hr, hp⟩ := anyWithin_reaches overlapCase_reaches_rightBeforeLeft
    exact ⟨m, hr, rightBeforeLeft_of_test hp⟩
  · rcases (walk_safe overlapCase_walk_plain overlapCasePlainNode_parts env).2.2.1 m hr with
      hm | ⟨x, hx, ht⟩
    · exact overlapCasePlainNode_not_rightBeforeLeft (walk_reaches overlapCase_walk_plain hm)
    · have hs : m.store = x.store := (terminate_shape ht).2.2.2.1
      intro hrb
      apply overlapCasePlainNode_not_rightBeforeLeft (walk_reaches overlapCase_walk_plain hx)
      unfold RightBeforeLeft at hrb ⊢
      rw [← hs]
      exact hrb

end Kernel
