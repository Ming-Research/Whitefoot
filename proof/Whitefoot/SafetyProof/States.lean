import Whitefoot.SafetyProof.Start

namespace Kernel

open ReadyArrivalsProof

variable {R : Reader} {w : Witness R} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}

/-- In an execution that overlaps no members every ready strand is covered, by
part L8's statements. -/
theorem coveredInOrder (covered : StepStaysCovered) (accepts : R.Accepts src) (h : StatePremises (R := R) src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior)) (none_ : NoneTaken m) :
    ArrivalsCoveredIn (R.setting src) (R.symbolic src) (R.derives src) (R.history src)
      (R.symbolic src).joinOf (R.symbolic src).preds (R.symbolic src).opens referentBinding SPt.of
      ((m :: prior).map (Machine.asStatements (R.code src))) :=
  describedRunsCovered (R.setting src) (R.symbolic src) (R.derives src) (R.history src)
    (R.symbolic src).joinOf (R.symbolic src).preds (R.symbolic src).opens referentBinding SPt.of
    covered h.laws h.sound accepts.headers (codeFormed_of h.ordered accepts.complete.2.2.2) _
    (h.inOrder.describes free m prior ex none_)

/-- No strand is stuck for a reason of an operation's, a subscript's or a
run's: in an execution that overlaps no members by the states that cover it,
in any other by the premise about the members' obligations. -/
theorem operationsExcluded (covered : StepStaysCovered) (accepts : R.Accepts src)
    (h : StatePremises (R := R) src env start received) (free : RaceFreeRuns (R.started src start received) env) :
    StopsExcluded (R.started src start received) env .operations := by
  intro m s why reach stuck
  obtain ⟨prior, ex⟩ := execution_of_reaches reach
  rcases memberKinds m with kind | kind
  · exact h.inOrder.stops free m prior ex kind (coveredInOrder covered accepts h free ex kind) s why stuck
  · exact h.overlapped free m prior ex kind s why stuck

end Kernel
