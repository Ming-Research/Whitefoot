import Whitefoot.FirstCaseWalk
import Whitefoot.ConcurrencyProof.MemberRestrict

/-!
# The first case's safety, its ends and the absence of a stop where all wait

The walk of every interleaving of the first concurrent case
(`FirstCaseWalk.lean`) proves three statements of `FirstCase.lean` for every
environment with every order open:

- `FirstCaseEnds`: a machine an execution reaches at which no strand has a
  step passes the walk's test of an end (`walk_final`), so the execution has
  ended there with status 0 and the shared object's end of life after the
  ends of its handles and before the end;
- `FirstCaseNoStall`: a machine where every strand that has not completed
  waits has no step and has not ended, which `FirstCaseEnds` excludes;
- `FirstCaseSafe`: every machine an execution reaches passes `checked`
  (`walk_reaches`), so no strand is stuck there (`checked_not_stuck`); from
  it some execution goes on to a machine at which no strand has a step
  (`walk_ends`), whose trace has no race by `racesE`, so none by `races`
  (`racesE_of_races`), and the trace of the machine before it is a prefix of
  that trace (`prefix_of_reaches`), so it has no race either
  (`race_of_prefix`).
-/

namespace Kernel

theorem firstCaseEnds : FirstCaseEnds := by
  intro env m hr hf
  obtain ⟨w, hp⟩ := reaches_iff_path.mp hr
  have h := walk_final (firstCase_walk_every env) hp hf
  simp only [endsSafely, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2⟩

theorem firstCaseNoStall : FirstCaseNoStall := by
  intro env m hr hstall
  obtain ⟨hf, hnone, _, _⟩ := hstall
  have hend := (firstCaseEnds env m hr hf).1
  rw [hnone] at hend
  cases hend

theorem firstCaseSafe : FirstCaseSafe := by
  intro env m hr
  refine ⟨fun s why => checked_not_stuck (walk_reaches (firstCase_walk_every env) hr) env s why, ?_⟩
  intro hrace
  obtain ⟨n, hmn, hfn⟩ := walk_ends (firstCase_walk_every env) hr
  obtain ⟨u, hu⟩ := reaches_iff_path.mp hr
  obtain ⟨v, hv⟩ := reaches_iff_path.mp hmn
  have h := walk_final (firstCase_walk_every env) (Confluence.Path.append hu hv) hfn
  have hclean : racesE n.trace.toList = false := by
    cases hn : racesE n.trace.toList with
    | false => rfl
    | true => simp [endsSafely, hn] at h
  have hn : Race n.trace := race_of_prefix hrace (prefix_of_reaches hr hmn)
  have := racesE_of_races hn
  rw [hclean] at this
  cases this

end Kernel
