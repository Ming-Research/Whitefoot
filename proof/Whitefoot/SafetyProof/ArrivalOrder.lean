module

public import Whitefoot.OwnProofs.WholeRuns
public import Whitefoot.SafetyProof.PrefixInduction
public import Whitefoot.SafetyProof.SequentialArrivals

/-!
# The order of a step, from the counts had on arrival

`orderStep` proves that a step makes no race and keeps the handles in order. It
reads the count of handles at the machine reached and at each of its strict
predecessors, on every path. `Realized.orderStep` gives it both from the arrival, whose proof reads no race, no order and no row of the machine reached.
`SequentialArrivals.orderStep` gives it the counts a lawful reading has of an
execution whose launches run in order.

What else `orderStep` asks of the step stays a premise here: the soundness of
the separation answers, that the parts cover the machine, the locality of its
rows and the layers of the routes that keep frozen values for them.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L4's relation, part L12's order and part L1's machine.
-/

@[expose] public section


namespace Kernel

variable {C P Ty Q : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {u m : Machine P} {src : StepSource}
  {J : Judges Q} {V : Views Q} {den : Denotes Q}

omit [DecidableEq Ty] in
/-- What holds at each machine the execution's run stepped from before `m` holds
at the execution's own strict predecessors of `m`. -/
theorem Realized.before_of_run (R : Realized C P Ty) {K : Machine P → Prop} (past : R.run.Before K m) :
    PrefixInduction.Before R.code R.env K m :=
  fun u v src reach step rest => past u v src (Realized.run_at.mpr reach) step (Realized.run_passes.mpr rest)

/-- One step of the joint induction for frames, counts and order. The arrival
comes first and the order reads its count. -/
theorem Realized.orderStep (h : R.run.Arrival u) (past : CountSteps.EvidenceBefore R.run m)
    (step : stepAt R.code R.env u src = some m) (arrived : R.run.Arrived m) (captures : R.run.Carries u src m)
    (entries : R.run.EntryNodes m) (free : ¬ Race u.trace) (order : HandlesInOrder u)
    (sound : SeparationSound J V den) (choice : PermittedChoice J V R.env) (values : StartArgsAreValues R.code)
    (covered : CoveredThrough R.code R.env V den m) (positions : PositionReadsApart J V den)
    (sites : SitesFaithfulIn R.code J V den R.env m) (localRows : RowsStayLocalIn R.code R.env m)
    (layered : RowsKeptBy (FrozenBorrow.Order.Supported R.code R.env V den m) R.code R.env m)
    (tails : FirstFrameTailsIn R.code V R.env m) (names : CopiesUnnamedIn R.code R.env m) :
    R.run.Arrival m ∧ ¬ Race m.trace ∧ HandlesInOrder m :=
  have next := h.step past arrived captures entries step
  ⟨next, PrefixInduction.orderStep (Realized.run_at.mp (OpenStates.reaches_of_agreed h.agreed)) step free order sound choice values covered
    positions sites localRows layered tails names (R.before_of_run past.counts)
    next.counted⟩

/-- The same step where launches run in order, from the counts of the readings
that stand in for the frames of `R`, one for the machine reached and one for
each of its strict predecessors. -/
theorem SequentialArrivals.orderStep {D B : Type} [Code D B]
    (past : PrefixInduction.Before R.code R.env (Supplied D B R) m) (here : Supplied D B R m)
    (reach : Reaches R.code R.env (Machine.start R.code) u) (step : stepAt R.code R.env u src = some m)
    (free : ¬ Race u.trace) (order : HandlesInOrder u)
    (sound : SeparationSound J V den) (choice : PermittedChoice J V R.env) (values : StartArgsAreValues R.code)
    (covered : CoveredThrough R.code R.env V den m) (positions : PositionReadsApart J V den)
    (sites : SitesFaithfulIn R.code J V den R.env m) (localRows : RowsStayLocalIn R.code R.env m)
    (layered : RowsKeptBy (FrozenBorrow.Order.Supported R.code R.env V den m) R.code R.env m)
    (tails : FirstFrameTailsIn R.code V R.env m) (names : CopiesUnnamedIn R.code R.env m) :
    ¬ Race m.trace ∧ HandlesInOrder m :=
  have both := counts past here
  PrefixInduction.orderStep reach step free order sound choice values covered positions sites localRows layered tails names
    both.1 both.2

end Kernel
