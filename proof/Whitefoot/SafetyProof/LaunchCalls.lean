import Whitefoot.SafetyProof.SelectedLanding
import Whitefoot.LaunchHistory
import Whitefoot.LaunchPrefix
import Whitefoot.QueryAnswers

/-! # Calls at a pending launch [EFF-5, SAFE-2]

The selected sequence fixes both readings. Its last machine may already
have a loop view. The call proof reads only the nodes and the incoming
steps, leaving the site's own judgment to the launch proof. -/

namespace Kernel

open CallProof PrefixInduction ReadyArrivalsProof ArrivalValues DescribeProof

variable {R : Reader} {src : SourceProgram} {env : Env}
    {start : EntryStart} {received : start.Formed} {ms : Nat → Machine SourcePt}
    {ss : Nat → StepSource} {n : Nat}

theorem Witness.launchValues (w : Witness R)
    (path : SelectedPrefix (R.started src start received) env ms ss n)
    (values : Nat → Frame SourcePt → Valuation) :
    ∃ history v, Ledger.OnPrefix (R.started src start received) env ms ss n history ∧
      ∀ i ≤ n, Followed (R.started src start received) env (ms i) (history (ms i)) ∧
        ((w.withValues v).realized src env start received).val (ms i) = values i ∧
        ((w.withValues v).realization src).val (ms i) = values i := by
  obtain ⟨history, v, saved, eq⟩ := Ledger.onPrefixWithValues path.start path.taken values
  exact ⟨history, v, saved, fun i le => ⟨(saved.cut le).followed, eq i le, eq i le⟩⟩

theorem Witness.callsAtLaunch (w : Witness R)
    {atNode : Nat → Nat → Option (State (R.setting src))} {heads : Nat → Nat → Option String}
    {sites : ReaderSites R src w.nodeOf.node atNode heads}
    {history : Machine SourcePt → Ledger}
    (path : Ledger.OnPrefix (R.started src start received) env ms ss n history)
    (ordered : NoneTaken (ms n)) (v : Machine SourcePt → Frame SourcePt → Valuation)
    (e : EntryCall R.BodyTy) (reading : RunReading SourcePt R.OverlapPlace R.BodyTy) :
    letI := R.bodyTypes src
    let c := R.started src start received
    let r := (w.withValues v).realization src
    let calls := fun j => CallsAt (R.functions src) c r (R.judges src) reading env e (R.cells src)
      (R.answers src) w.nodeOf.node v ms j false
    CallBasis (R.functions src) c r e (R.cells src) (R.answers src) w.views w.nodeOf.node v →
    (∀ j ≤ n, PrefixReads sites env start received (ms j) (prior ms j) v) →
    (∀ j ≤ n, (∀ k < j, calls k) →
      StateAnswersAt c env (R.cells src) (R.answers src) w.nodeOf.node v (ms j) →
      SelectedCallArrival (R.functions src) c r (R.judges src) reading env e (R.cells src)
        (R.answers src) w.nodeOf.node v ms j ss false) →
    ∀ j ≤ n, calls j := by
  letI := R.bodyTypes src
  intro c r calls basis reads provide
  have selected : SelectedPrefix c env ms ss n := ⟨path.start, path.taken⟩
  refine callsOnSelected (runs := false) basis selected ordered ?_
  intro j le before
  have order := LaunchFrame.earlier (selected.run.started le)
    (selected.run.reaches le (Nat.le_refl n)) ordered
  exact provide j le before ((reads j le).answers (PrefixInduction.actual (selected.cut le).run) order)

#print axioms Witness.launchValues
#print axioms Witness.callsAtLaunch

end Kernel
