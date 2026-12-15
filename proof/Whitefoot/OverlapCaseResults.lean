import Whitefoot.OverlapCaseWalk
import Whitefoot.ConcurrencyProof.MemberRestrict

/-!
# The first case of automatic overlap: what its executions do

The walks of `OverlapCaseWalk.lean` prove seven statements of
`OverlapCase.lean` about the executions of the case's code with its site,
under every environment with every order open, whether it takes the site or
not.

- Every environment chooses at the case's one site as the choice that
  overlaps nothing does or as the one that takes the site, so one of the two
  walks is true under it (`overlapCase_walk_every`), and `walk_safe_choice`
  turns it into the absence of a stuck strand, the test where no strand has
  a step at every end (`overlapCase_final`) and an end reachable from every
  machine; `walk_reaches` gives the test at each machine
  (`overlapCase_history`).
- `walk_safe` carries the walk of the source executed in order to every
  environment: every execution of it can end (`overlapCase_plain_ends`), and
  every end is alike the in-order end (`overlapCase_plain_final`).
- `OverlapCaseSafe`: a race in a machine's trace would be a race in the
  trace of an end reached from it (`prefix_of_reaches`, `race_of_prefix`),
  which the check by events would find (`racesE_of_races`), as in
  `firstCaseSafe`.
- `OverlapCaseKeepsInOrder`, `OverlapCaseKeepsInOrderOneCode`: two ends each
  alike the in-order end are alike each other (`endsAlike_alike`).
- `OverlapCaseHostHistory`: a machine that has not ended has no host event,
  as the start of the source in order; one that has has the end and history
  of the in-order end, which an execution of the source in order reaches.
- `OverlapCaseOverlapShows`: the kernel's search under the choice that takes
  the site (`overlapCase_reaches_rightBeforeLeft`, `anyWithin_reaches`), and
  the walk of the source in order, which tests at each machine that `left`
  and `right` do not hold 0 and 5.
-/

namespace Kernel

/-- Under every environment, the walk of the case's code under the choice
that environment makes at the site is true. -/
theorem overlapCase_walk_every (env : Env) :
    ∃ e₀ : Env, env.overlap [] 0 = e₀.overlap [] 0 ∧
      walk overlapCaseCode e₀.unordered (overlapCaseNode e₀) (fun _ _ => ()) overlapCaseLeaf
        overlapCaseWalkSteps () (Machine.start overlapCaseCode) = true := by
  have key : ∀ b, env.overlap [] 0 = b → ∃ e₀ : Env, env.overlap [] 0 = e₀.overlap [] 0 ∧
      walk overlapCaseCode e₀.unordered (overlapCaseNode e₀) (fun _ _ => ()) overlapCaseLeaf
        overlapCaseWalkSteps () (Machine.start overlapCaseCode) = true := by
    intro b hb
    cases b with
    | false => exact ⟨{}, hb, overlapCase_walk_inOrder⟩
    | true => exact ⟨overlapTaken, hb, overlapCase_walk_taken⟩
  exact key _ rfl

/-- What `walk_safe_choice` gives of the case's code under every
environment: no stuck strand, the test where no strand has a step at every
end, and an end reachable from every machine. -/
theorem overlapCase_safe_choice (env : Env) :
    (∀ m, Reaches overlapCaseCode env.unordered (Machine.start overlapCaseCode) m →
      ∀ s why, stepStrand overlapCaseCode env.unordered m s ≠ .stop (.stuck why)) ∧
    (∀ w m, Confluence.Path (stepBy overlapCaseCode env.unordered) (Machine.start overlapCaseCode) w m →
      Final overlapCaseCode env.unordered m →
      overlapCaseLeaf (carryAlong overlapCaseCode env.unordered (fun _ _ => ()) ()
        (Machine.start overlapCaseCode) w) m = true) ∧
    (∀ m, Reaches overlapCaseCode env.unordered (Machine.start overlapCaseCode) m →
      ∃ m', Reaches overlapCaseCode env.unordered m m' ∧ Final overlapCaseCode env.unordered m') := by
  obtain ⟨e₀, hk, hw⟩ := overlapCase_walk_every env
  exact walk_safe_choice hw overlapCaseNode_parts env hk

/-- Every end of the case's code, under every environment, passes the test
where no strand has a step. -/
theorem overlapCase_final {env : Env} {m : Machine SourcePt}
    (hr : Reaches overlapCaseCode env.unordered (Machine.start overlapCaseCode) m)
    (hf : Final overlapCaseCode env.unordered m) :
    m.ended = some (.owned (exitStatusValue 0)) ∧ racesE m.trace.toList = false ∧
      endsAlike overlapCaseInOrderEnd m = true ∧ membersCompleteTest m = true := by
  obtain ⟨w, hp⟩ := reaches_iff_path.mp hr
  exact overlapCaseLeaf_parts ((overlapCase_safe_choice env).2.1 w m hp hf)

/-- Some execution of the case's code, under every environment, ends. -/
theorem overlapCase_ends (env : Env) :
    ∃ m, Reaches overlapCaseCode env.unordered (Machine.start overlapCaseCode) m ∧
      Final overlapCaseCode env.unordered m :=
  (overlapCase_safe_choice env).2.2 _ (Reaches.refl _)

/-- Every machine an execution of the case's code reaches, under every
environment, has the end and external history of a machine the source in
order reaches. -/
theorem overlapCase_history {env : Env} {m : Machine SourcePt}
    (hr : Reaches overlapCaseCode env.unordered (Machine.start overlapCaseCode) m) :
    overlapCaseHistoryAlike m = true := by
  obtain ⟨e₀, hk, hw⟩ := overlapCase_walk_every env
  have hagree : ∀ x, overlapCaseNode e₀ x = true → inputFree overlapCaseCode x = true ∧
      ∀ st ∈ x.strands, ∀ k', choiceKey overlapCaseCode x st = some k' →
        env.overlap k'.1 k'.2 = e₀.overlap k'.1 k'.2 := by
    intro x hx
    obtain ⟨hin, _, hch⟩ := overlapCaseNode_parts x hx
    refine ⟨hin, fun st hst k' hk' => ?_⟩
    rw [key_of_choiceAt hch hst hk']
    exact hk
  have he : walk overlapCaseCode env.unordered (overlapCaseNode e₀) (fun _ _ => ()) overlapCaseLeaf
      overlapCaseWalkSteps () (Machine.start overlapCaseCode) = true := by
    rw [walk_unordered_choice hagree]
    exact hw
  exact overlapCaseNode_history (walk_reaches he hr)

/-- Some execution of the source executed in order, under every environment,
ends. -/
theorem overlapCase_plain_ends (env : Env) :
    ∃ m, Reaches overlapCasePlainCode env.unordered (Machine.start overlapCasePlainCode) m ∧
      Final overlapCasePlainCode env.unordered m :=
  (walk_safe overlapCase_walk_plain overlapCasePlainNode_parts env).2.2 _ (Reaches.refl _)

/-- Every end of the source executed in order, under every environment, has
status 0 and is alike the in-order end. -/
theorem overlapCase_plain_final {env : Env} {m : Machine SourcePt}
    (hr : Reaches overlapCasePlainCode env.unordered (Machine.start overlapCasePlainCode) m)
    (hf : Final overlapCasePlainCode env.unordered m) :
    m.ended = some (.owned (exitStatusValue 0)) ∧ endsAlike overlapCaseInOrderEnd m = true := by
  obtain ⟨w, hp⟩ := reaches_iff_path.mp hr
  exact overlapCasePlainLeaf_parts
    ((walk_safe overlapCase_walk_plain overlapCasePlainNode_parts env).2.1 w m hp hf)

/-- The walk of the source executed in order is true under every environment
with every order open. -/
theorem overlapCase_walk_plain_every (env : Env) :
    walk overlapCasePlainCode env.unordered overlapCasePlainNode (fun _ _ => ()) overlapCasePlainLeaf
      overlapCaseWalkSteps () (Machine.start overlapCasePlainCode) = true := by
  rw [walk_unordered_envFree (c := overlapCasePlainCode) (node := overlapCasePlainNode)
    (env₂ := ({} : Env)) fun x hx => (overlapCasePlainNode_parts x hx).1]
  exact overlapCase_walk_plain

theorem overlapCaseSafe : OverlapCaseSafe := by
  intro env
  obtain ⟨hstuck, hleaf, hends⟩ := overlapCase_safe_choice env
  refine ⟨?_, hends⟩
  intro m hr
  refine ⟨hstuck m hr, ?_⟩
  intro hrace
  obtain ⟨n, hmn, hfn⟩ := hends m hr
  obtain ⟨u, hu⟩ := reaches_iff_path.mp hr
  obtain ⟨v, hv⟩ := reaches_iff_path.mp hmn
  have hclean := (overlapCaseLeaf_parts (hleaf (u ++ v) n (Confluence.Path.append hu hv) hfn)).2.1
  have hn : Race n.trace := race_of_prefix hrace (prefix_of_reaches hr hmn)
  have := racesE_of_races hn
  rw [hclean] at this
  cases this

theorem overlapCaseEnds : OverlapCaseEnds := by
  intro env m hr hf
  exact (overlapCase_final hr hf).1

theorem overlapCaseKeepsInOrder : OverlapCaseKeepsInOrder := by
  intro env
  obtain ⟨m₀, hr₀, hf₀⟩ := overlapCase_plain_ends env
  obtain ⟨m₁, hr₁, hf₁⟩ := overlapCase_ends env
  refine ⟨fun m hr hf => ⟨m₀, hr₀, hf₀, ?_⟩, fun m' hr' hf' => ⟨m₁, hr₁, hf₁, ?_⟩⟩
  · exact endsAlike_alike (overlapCase_final hr hf).2.2.1 (overlapCase_plain_final hr₀ hf₀).2
  · exact endsAlike_alike (overlapCase_final hr₁ hf₁).2.2.1 (overlapCase_plain_final hr' hf').2

theorem overlapCaseKeepsInOrderOneCode : OverlapCaseKeepsInOrderOneCode := by
  intro env
  obtain ⟨m₀, hr₀, hf₀⟩ := overlapCase_ends env.inOrder
  obtain ⟨m₁, hr₁, hf₁⟩ := overlapCase_ends env
  refine ⟨fun m hr hf => ⟨m₀, hr₀, hf₀, ?_⟩, fun m' hr' hf' => ⟨m₁, hr₁, hf₁, ?_⟩⟩
  · exact endsAlike_alike (overlapCase_final hr hf).2.2.1 (overlapCase_final hr₀ hf₀).2.2.1
  · exact endsAlike_alike (overlapCase_final hr₁ hf₁).2.2.1 (overlapCase_final hr' hf').2.2.1

theorem overlapCaseHostHistory : OverlapCaseHostHistory := by
  intro env m hr
  obtain ⟨r, hr', hcase⟩ := overlapCaseHistoryAlike_parts (overlapCase_history hr)
  rcases hcase with ⟨hnone, hempty⟩ | ⟨hend, hhist⟩
  · refine ⟨Machine.start overlapCasePlainCode, Reaches.refl _, hnone.symm, ?_⟩
    rw [hempty]
    rfl
  · obtain ⟨m₀, hr₀, hf₀⟩ := overlapCase_plain_ends env
    obtain ⟨r₀, hr₀', _, he₀, hh₀⟩ := endsAlike_sound (overlapCase_plain_final hr₀ hf₀).2
    obtain rfl : r = r₀ := Option.some.inj (hr'.symm.trans hr₀')
    exact ⟨m₀, hr₀, he₀.trans hend.symm, hh₀.trans hhist.symm⟩

theorem overlapCaseMembersReturn : OverlapCaseMembersReturn := by
  intro env m hr hf
  exact membersComplete_of_test (overlapCase_final hr hf).2.2.2

theorem overlapCaseOverlapShows : OverlapCaseOverlapShows := by
  refine ⟨?_, fun env m hr => ?_⟩
  · obtain ⟨m, hr, hp⟩ := anyWithin_reaches overlapCase_reaches_rightBeforeLeft
    exact ⟨m, hr, rightBeforeLeft_of_test hp⟩
  · exact overlapCasePlainNode_not_rightBeforeLeft (walk_reaches (overlapCase_walk_plain_every env) hr)

end Kernel
