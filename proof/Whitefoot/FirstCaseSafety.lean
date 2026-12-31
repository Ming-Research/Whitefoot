module

public import Whitefoot.FirstCaseWalk
public import Whitefoot.ConcurrencyProof.MemberRestrict

/-!
# The first case's safety, its ends and the absence of a stop where all wait

The walk of every interleaving of the first concurrent case under the empty
environment (`FirstCaseWalk.lean`), carried to every environment with every
order open by `walk_safe` (`WalkSafe.lean`), proves three statements of
`FirstCase.lean`. Under such an environment an execution reaches a machine
the walk reaches or the host's termination of one, which takes no step of a
strand, adds no access to the trace and has `endedByHost` set
(`terminate_shape`).

- `FirstCaseEnds`: a machine an execution reaches at which no source has a
  step and that the host did not end is one the walk reaches at which no
  source has a step under the empty environment, so it passes the walk's
  test of an end: the execution has ended there with status 0 and the shared
  object's end of life after the ends of its handles and before the end;
- `FirstCaseNoStall`: a machine where every strand that has not completed
  waits has no step and has not ended, so the host did not end it, and
  `FirstCaseEnds` excludes it;
- `FirstCaseSafe`: no machine an execution reaches has a stuck strand; the
  machine, or the one the host terminated, is one the walk reaches, from
  which some execution goes on to a machine at which no source has a step,
  whose trace has no race by `racesE`, so none by `races`
  (`racesE_of_races`), and the trace of the machine before it is a prefix of
  that trace (`prefix_of_reaches`), so it has no race either
  (`race_of_prefix`); the host's termination adds no access, so a race of
  the terminated machine's trace is one of the trace before it
  (`race_of_push`).
-/

@[expose] public section


namespace Kernel

/-- The machine at which no source steps under an environment with every
order open, reached by an execution the host did not end, passes the walk's
test of an end. -/
theorem firstCase_final_leaf {env : Env} {m : Machine SourcePt}
    (hr : Reaches firstCaseCode env.unordered (Machine.start firstCaseCode) m)
    (hf : Final firstCaseCode env.unordered m) (hb : m.endedByHost = false) :
    ∃ p, firstCaseEndsWell p m = true := by
  obtain ⟨hr₀, hf₀⟩ := (walk_safe firstCase_walk firstCaseNode_parts env).2.1 m hr hf hb
  obtain ⟨w, hp⟩ := reaches_iff_path.mp hr₀
  exact ⟨_, walk_final firstCase_walk hp hf₀⟩

theorem firstCaseEnds : FirstCaseEnds := by
  intro env m hr hf hb
  obtain ⟨_, hleaf⟩ := firstCase_final_leaf hr hf hb
  obtain ⟨hend, hlife, _⟩ := firstCaseEndsWell_safety hleaf
  exact ⟨hend, hlife⟩

theorem firstCaseNoStall : FirstCaseNoStall := by
  intro env m hr hstall
  obtain ⟨hf, hnone, _, _⟩ := hstall
  rcases (walk_safe firstCase_walk firstCaseNode_parts env).2.2.1 m hr with hm | ⟨x, _, ht⟩
  · have hb := (checked_parts m (firstCaseNode_parts m (walk_reaches firstCase_walk hm))).2.2.2
    have hend := (firstCaseEnds env m hr hf hb).1
    rw [hnone] at hend
    cases hend
  · have hend := (terminate_shape ht).1
    rw [hnone] at hend
    cases hend

/-- No machine the walk reaches has a race in its trace. -/
theorem firstCase_walk_no_race {x : Machine SourcePt}
    (hx : Reaches firstCaseCode ({} : Env).unordered (Machine.start firstCaseCode) x) :
    ¬ Race x.trace := by
  intro hrace
  obtain ⟨n, hxn, hfn⟩ := walk_ends firstCase_walk hx
  obtain ⟨u, hu⟩ := reaches_iff_path.mp hx
  obtain ⟨v, hv⟩ := reaches_iff_path.mp hxn
  have h := walk_final firstCase_walk (Confluence.Path.append hu hv) hfn
  have hclean : racesE n.trace.toList = false := (firstCaseEndsWell_safety h).2.2
  have hn : Race n.trace := race_of_prefix hrace (prefix_of_reaches hx hxn)
  have := racesE_of_races hn
  rw [hclean] at this
  cases this

theorem firstCaseSafe : FirstCaseSafe := by
  intro env m hr
  obtain ⟨hstuck, _, reach, _⟩ := walk_safe firstCase_walk firstCaseNode_parts env
  refine ⟨hstuck m hr, ?_⟩
  intro hrace
  rcases reach m hr with hm | ⟨x, hx, ht⟩
  · exact firstCase_walk_no_race hm hrace
  · obtain ⟨_, _, _, _, v, hv⟩ := terminate_shape ht
    rcases hv with hv | hv
    · rw [hv] at hrace
      exact firstCase_walk_no_race hx (race_of_push hrace fun _ h => by cases h)
    · rw [hv] at hrace
      exact firstCase_walk_no_race hx hrace

end Kernel
