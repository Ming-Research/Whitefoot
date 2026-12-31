module

public import Whitefoot.SafetyProof.Start

@[expose] public section


namespace Kernel

open ReadyArrivalsProof

variable {R : Reader} {w : Witness R} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}

/-- In an execution that overlaps no members, part L8 covers each ready
frame in a function of the source. -/
theorem coveredInOrder (covered : StepStaysCovered) (accepts : R.Accepts src) (h : StatePremises (R := R) src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior)) (none_ : NoneTaken m) :
    ArrivalsCoveredIn (R.setting src) (R.symbolic src) (R.derives src) (R.history src)
      (R.symbolic src).joinOf (R.symbolic src).preds (R.symbolic src).opens referentBinding SPt.of (R.InSource src)
      ((m :: prior).map (Machine.asStatements (R.code src))) :=
  describedRunsCovered (R.setting src) (R.symbolic src) (R.derives src) (R.history src)
    (R.symbolic src).joinOf (R.symbolic src).preds (R.symbolic src).opens referentBinding SPt.of (R.InSource src)
    covered h.laws h.sound accepts.headers (codeFormed_of h.ordered accepts.complete.2.2.2) _
    (h.inOrder.describes free m prior ex none_)

/-- No strand is stuck for a reason of an operation's, a subscript's or a
run's: in an execution that overlaps no members, by the states that cover it
where it runs the source, and by the trusted base where it runs a definition the
build supplies, which was entered as its declaration asks; in any other
execution by the premise about the members' obligations. -/
theorem operationsExcluded (covered : StepStaysCovered) (accepts : R.Accepts src)
    (definitions : SuppliedMeets (R.setting src) (R.history src) (R.declaration src) (R.layout src) (R.code src) env
      (R.startOf src start))
    (h : StatePremises (R := R) src env start received) (free : RaceFreeRuns (R.started src start received) env) :
    StopsExcluded (R.started src start received) env .operations := by
  intro m s why reach stuck
  obtain ⟨prior, ex⟩ := execution_of_reaches reach
  rcases memberKinds m with kind | kind
  · by_cases source : RunsSource (R := R) src m s
    · exact h.inOrder.stops free m prior ex kind (coveredInOrder covered accepts h free ex kind) s why source stuck
    · intro owner
      have entered := h.supplied free m prior ex kind
      rw [stepStrand_started] at stuck
      obtain ⟨st, f, runs, outside⟩ := entered.runs s why source stuck owner
      obtain ⟨m₀, s₀, st₀, f₀, fn, sig, ty, written, x⟩ := entered.entries s st f runs outside
      exact (definitions m₀ m s₀ s st₀ st f₀ f fn sig ty written x.began x.entry x.first x.since x.runs x.invocation x.point
        x.declared x.meets).1 why stuck
  · exact h.overlapped free m prior ex kind s why stuck

end Kernel
