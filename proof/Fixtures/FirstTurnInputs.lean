import Whitefoot.SafetyProof.EntryPaths
import Whitefoot.SafetyProof.MemberAttempt

namespace Kernel.MemberEntry
open CallProof

variable {R : Reader} {w : Witness R} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
  {env : Env} {permits : HostPermits} {ms : Nat → Machine SourcePt} {p : Nat} {y : StrandId} {k : MemberKey}

/-- The input field of the first turn, on the given indexing of the history. -/
example (accepted : R.Accepts src) (rows : RowPremises w src env start received)
    (formed : SitesFormed (R.code src)) (reads : R.Reads src)
    (names : ReaderNames (R.code src).base.params (R.code src).base.source)
    (run : RunTo (R.started src start received) env ms p)
    (starter : ∀ i, i < p → StarterPremise w src start received env (ms p) (ms (i+1)) y k)
    (kept : EntryKept w src) :
    ∀ i st g es cs q, ∀ L : MemberLaunch (R.started src start received) env ms p i st g es cs q y k,
      Layers (R.started src start received) env (R.judges src) (R.views src) ms p i y →
      SourceBatch (R.started src start received) (ms i) (ms (i+1)) st g es cs q →
      LaunchInputs w src start received run L :=
  firstTurnInputs accepted rows formed reads names run starter kept

/-- The values field starts from this launch, even when other strands have since run. -/
example (accepted : R.Accepts src) (rows : RowPremises w src env start received)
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
      LaunchInputs w src start received run L ∧ BirthValues w src start received run L :=
  firstTurnBirth accepted rows formed reads names run starter kept base past

end Kernel.MemberEntry
