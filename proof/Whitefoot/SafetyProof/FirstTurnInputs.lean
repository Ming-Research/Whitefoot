module

public import Whitefoot.SafetyProof.EntryPaths
public import Whitefoot.SafetyProof.MemberAttempt

@[expose] public section

namespace Kernel.MemberEntry
open CallProof PrefixInduction ReadyArrivalsProof

variable {R : Reader} {w : Witness R} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
  {env : Env} {permits : HostPermits} {ms : Nat → Machine SourcePt} {p : Nat} {y : StrandId} {k : MemberKey}

/-- The input field of the first turn, on the given indexing of the history. -/
theorem firstTurnInputs (accepted : R.Accepts src) (rows : RowPremises w src env start received)
    (formed : SitesFormed (R.code src)) (reads : R.Reads src)
    (names : ReaderNames (R.code src).base.params (R.code src).base.source)
    (run : RunTo (R.started src start received) env ms p)
    (starter : ∀ i, i < p → StarterPremise w src start received env (ms p) (ms (i+1)) y k)
    (kept : EntryKept w src) :
    ∀ i st g es cs q, ∀ L : MemberLaunch (R.started src start received) env ms p i st g es cs q y k,
      Layers (R.started src start received) env (R.judges src) (R.views src) ms p i y →
      SourceBatch (R.started src start received) (ms i) (ms (i+1)) st g es cs q →
      LaunchInputs w src start received run L := by
  intro i st g es cs q L layers batch
  have history := beforeLaunch accepted rows formed reads names (starter i L.begins.lt) (entryCarries kept)
  exact prepareLaunch history ms p i run rfl rfl st g es cs q L batch layers

#print axioms firstTurnInputs

/-- The values field starts from this launch, even when other strands have since run. -/
theorem firstTurnBirth (accepted : R.Accepts src) (rows : RowPremises w src env start received)
    (formed : SitesFormed (R.code src)) (reads : R.Reads src)
    (names : ReaderNames (R.code src).base.params (R.code src).base.source)
    (run : RunTo (R.started src start received) env ms p)
    (starter : ∀ i, i < p → StarterPremise w src start received env (ms p) (ms (i+1)) y k)
    (kept : EntryKept w src) (base : R.TrustedBase permits src env start)
    (past : PrefixInduction.Before (R.started src start received) env
      (fun v => ¬ Race v.trace ∧ Prior v) (ms p)) :
    ∀ i st g es cs q, ∀ L : MemberLaunch (R.started src start received) env ms p i st g es cs q y k,
      i < p ∧ (ms i).taken < (ms p).taken ∧
      Layers (R.started src start received) env (R.judges src) (R.views src) ms p i y ∧
      SourceBatch (R.started src start received) (ms i) (ms (i+1)) st g es cs q ∧
      LaunchInputs w src start received run L ∧ BirthValues w src start received run L := by
  intro i st g es cs q L
  have lt := L.begins.lt
  have reach := run.started (Nat.le_of_lt lt)
  have step : stepAt (R.started src start received) env (ms i) (.strand st.id) =
      some (ms (i+1)) := L.begins.begins.step
  have rest := run.reaches (i := i+1) (j := p) lt (Nat.le_refl _)
  have strict := Nat.lt_of_lt_of_le (StrandSteps.taken_lt reach step)
    (StrandSteps.taken_le (reach.tail step) rest)
  have batch := sourceBatch L names (past _ _ _ reach step rest).2
  have layers := layersAt (y := y) (permittedLaunches_started (received := received) base.choice)
    run lt past
  have inputs := firstTurnInputs accepted rows formed reads names run starter kept i st g es cs q L layers batch
  exact ⟨lt, strict, layers, batch, inputs, launchValues w accepted base run L inputs⟩

#print axioms firstTurnBirth

end Kernel.MemberEntry
