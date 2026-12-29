import Whitefoot.SafetyProof.Composition
import Whitefoot.StateProof.MeasuredArrival
import Whitefoot.DescribeProof.Entries

namespace Kernel
open DescribeProof

/-- Recover each source record on its own prefix of the actual run.
Only the frame and its history are read as statements. The execution
and the proof that no permission was taken stay on the original list. -/
theorem safetyOfMeasuredPrefixes {R : Reader} {src : SourceProgram} {start : EntryStart} {env : Env}
    {received : start.Formed}
    (history : ∀ m prior, Execution (R.started src start received) env (m :: prior) → NoneTaken m →
      (∀ s why, stepStrand (R.started src start received) env m s ≠ .stop (.stuck why)) ∧
      (∀ s f, Ready (m.asStatements (R.code src)) s f → R.InSource src f.point →
        ∃ t inputs v, stateAt (R.symbolic src) (R.derives src) (SPt.of f.point) = some t ∧
          StateProof.Measured t (R.reading src (m.asStatements (R.code src))
            (prior.map (Machine.asStatements (R.code src))) s f) inputs v) ∧ ¬ Race m.trace) :
    (∀ m, Reaches (R.code src) env (R.startOf src start) m → NoneTaken m →
      ∀ s why, stepStrand (R.code src) env m s ≠ .stop (.stuck why)) ∧
    R.FactsHoldAt src env start ∧
    (∀ m, Reaches (R.code src) env (R.startOf src start) m → NoneTaken m → ¬ Race m.trace) := by
  refine safetyOfPrefixes (received := received) ?_
  intro m prior ex none_
  obtain ⟨moves, _, free⟩ := history m prior ex none_
  refine ⟨moves, ?_, free⟩
  refine property_in_view ex (Machine.asStatements (R.code src)) (Machine.asStatements_ids _)
    (fun pt a => ∃ t, stateAt (R.symbolic src) (R.derives src) (SPt.of pt) = some t ∧ Covers (R.setting src) t a) ?_
  intro n earlier sub s f ready source
  have run := execution_suffix _ n earlier ex sub
  have order := noneTaken_suffix prior m n earlier ex none_ sub
  obtain ⟨t, _, v, lookup, measured⟩ := (history n earlier run order).2.1 s f ready source
  exact ⟨t, lookup, v, measured.covered⟩

#print axioms safetyOfMeasuredPrefixes

end Kernel
