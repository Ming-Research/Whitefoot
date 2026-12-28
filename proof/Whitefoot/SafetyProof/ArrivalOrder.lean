import Whitefoot.SafetyProof.PrefixInduction
import Whitefoot.SafetyProof.SequentialArrivals

/-!
# The order of a step, from the counts had on arrival

`orderStep` proves that a step makes no race and keeps the handles in order. It
reads the count of handles at the machine reached and at each of its strict
predecessors, on every path. `Realized.Arrival.orderStep` gives it both from the
arrival, whose proof reads no race, no order and no row of the machine reached.
`SequentialArrivals.orderStep` gives it the counts a lawful reading has of an
execution whose launches run in order.

What else `orderStep` asks of the step stays a premise here: the soundness of
the separation answers, that the parts cover the machine, and the locality of
its rows.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L4's relation, part L12's order and part L1's machine.
-/

namespace Kernel

variable {C P Ty Q : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {u m : Machine P} {src : StepSource}
  {J : Judges Q} {V : Views Q} {den : Denotes Q}

/-- One step of the joint induction for frames, counts and order. The arrival
comes first and the order reads its count. -/
theorem Realized.Arrival.orderStep (h : R.Arrival u) (past : CountSteps.EvidenceBefore R m)
    (step : stepAt R.code R.env u src = some m) (arrived : R.Arrived m) (captures : R.Carries u src m)
    (entries : R.EntryNodes m) (free : ¬ Race u.trace) (order : HandlesInOrder u)
    (sound : SeparationSound J V den) (choice : PermittedChoice J V R.env) (values : StartArgsAreValues R.code)
    (covered : CoveredIn V den m) (positions : PositionReadsApart J V den)
    (sites : SitesFaithfulIn R.code J V den R.env m) (localRows : RowsStayLocalIn R.code R.env m)
    (tails : FirstFrameTailsIn R.code V R.env m) (names : CopiesUnnamedIn R.code R.env m) :
    R.Arrival m ∧ ¬ Race m.trace ∧ HandlesInOrder m :=
  have next := h.step past arrived captures entries step
  ⟨next, PrefixInduction.orderStep (OpenStates.reaches_of_agreed h.agreed) step free order sound choice values covered
    positions sites localRows tails names past.counts next.counted⟩

/-- The same step where launches run in order, from the counts of the readings
that stand in for the frames of `R`. -/
theorem SequentialArrivals.orderStep {D B : Type} [Code D B]
    (supplied : ∀ w, Reaches R.code R.env (Machine.start R.code) w → NoneTaken w → Supplied D B R w)
    (reach : Reaches R.code R.env (Machine.start R.code) u) (step : stepAt R.code R.env u src = some m)
    (inOrder : NoneTaken m) (free : ¬ Race u.trace) (order : HandlesInOrder u)
    (sound : SeparationSound J V den) (choice : PermittedChoice J V R.env) (values : StartArgsAreValues R.code)
    (covered : CoveredIn V den m) (positions : PositionReadsApart J V den)
    (sites : SitesFaithfulIn R.code J V den R.env m) (localRows : RowsStayLocalIn R.code R.env m)
    (tails : FirstFrameTailsIn R.code V R.env m) (names : CopiesUnnamedIn R.code R.env m) :
    ¬ Race m.trace ∧ HandlesInOrder m :=
  have both := counts supplied (reach.tail step) inOrder
  PrefixInduction.orderStep reach step free order sound choice values covered positions sites localRows tails names
    both.1 both.2

end Kernel
