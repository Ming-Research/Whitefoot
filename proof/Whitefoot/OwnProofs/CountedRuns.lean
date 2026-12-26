import Whitefoot.ConcurrencyProof.HeldLive
import Whitefoot.ConcurrencyProof.StrandSteps
import Whitefoot.OwnProofs.CountSteps
import Whitefoot.OwnProofs.ReturnStep
import Whitefoot.OwnProofs.SharesReached
import Whitefoot.OwnProofs.WaitingAbove

/-!
# The facts of the machines a run passes, proved in one induction

At every machine a realized run reaches whose rows keep the handles and whose
host takes and gives none, both invariants hold, each live object has the
handles the machine holds, and the
facts of `MachineFacts` hold (`reached_of_realizes`): each object a strand's
atomic statement holds or has begun on lives, a statement begins where its
strand holds nothing and names no state (`beginsUnheld_of_waits`,
`outsideState_of_unheld`), from which functions the program lets wait, and
the states of the objects fit their types, which is a premise
(`StateContentsFit`). The count and the life of the objects need one
induction. Each of these two facts at a machine rests on the
other at the machines before it: the count reads that such an object lives
(`Realized.Reached`), and such an object lives because its statement is one of
the handles counted and an object with a handle ends its life in no single
step (`HeldLive.All.step`). `Realized.Reached` of a machine speaks of every
machine that reaches it, by whatever path, so the induction is not on one path
but on what the strands have taken (`Machine.taken`), which rises at each step.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L4's relation and part L1's machine.
-/

namespace Kernel
namespace CountedRuns

open Strands

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty}

omit [DecidableEq Ty] in
private theorem grows {u v : Machine P} (path : R.Passes u v)
    (reach : R.At u) : u.taken ≤ v.taken := by
  induction path with
  | refl => exact Nat.le_refl _
  | step a b d src first _ ih =>
    exact Nat.le_trans (Nat.le_of_lt (StrandSteps.taken_lt reach.raw (reach.honest first))) (ih (reach.tail first))

/-- What `Realized.Reached` of a machine gives there: both invariants and the
count. -/
private theorem agreed (keeps : R.RowsKeepHandles) (bare : R.HostValuesHoldNoHandle)
    (exits : R.ExitsWalkTheirType) (starts : R.StartsWalkTheirType) {m : Machine P} (reach : R.Reached m) :
    R.AgreedRun m ∧ HandlesCountedIn m := by
  have run := allAgree_of_agreeing returnAgrees R m reach
  exact ⟨run, (CountSteps.counted keeps bare exits starts reach run).elim StrandCount.Count.counted fun h => h.2.1⟩

private theorem facts (real : R.realizes)
    (holds : R.provesHolds)
    (constants : constantsHeld R.tc R.prog (Machine.start R.code).store = true)
    (keeps : R.RowsKeepHandles) (bare : R.HostValuesHoldNoHandle)
    (exits : R.ExitsWalkTheirType) (starts : R.StartsWalkTheirType)
    (waiting : ∃ waits, WaitsFormed waits R.prog) (contents : R.StateContentsFit) :
    ∀ (n : Nat) (m : Machine P), R.At m → m.taken < n →
      R.facts m := by
  intro n
  induction n with
  | zero => exact fun _ _ below => absurd below (Nat.not_lt_zero _)
  | succ n ih =>
    intro m reach below
    have outside := outsideState_of_unheld (beginsUnheld_of_waits waiting ⟨real, holds, reach, constants, fun _ _ _ => trivial⟩)
      ⟨real, holds, reach, constants, fun _ _ _ => trivial⟩
    refine ⟨?_, outside, contents m reach⟩
    rcases reach.last with rfl | ⟨u, src, before, last⟩
    · exact HeldLive.All.initial R.code
    · have less : u.taken < n := Nat.lt_of_lt_of_le (StrandSteps.taken_lt before.raw (before.honest last)) (Nat.le_of_lt_succ below)
      have here : R.Reached u := ⟨real, holds, before, constants, fun w start path =>
        ih w start (Nat.lt_of_le_of_lt (grows path start) less)⟩
      exact HeldLive.All.step (ih u before less).statementsLive (OtherStep.Inv.path before.raw (OtherStep.Inv.start R.code))
        (agreed keeps bare exits starts here).2 (before.honest last)

end CountedRuns

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty}

/-- Every machine a realized run reaches is reached in the sense of part L4's
statements, holds both invariants, as each machine before it, and counts its
handles, where the rows keep the handles, the host takes and gives none, the
exits and starts carry their types' walks, the program says which functions
wait, and the states of the objects fit their types where a statement reads
them. Its other facts about the machines passed are proved, not assumed: that
the objects atomic statements hold live, with the count, and that a statement
begins where its strand holds nothing. -/
theorem SeqRun.reached_of_realizes (real : R.realizes)
    (holds : R.provesHolds)
    (constants : constantsHeld R.tc R.prog (Machine.start R.code).store = true)
    (keeps : R.RowsKeepHandles) (bare : R.HostValuesHoldNoHandle)
    (exits : R.ExitsWalkTheirType) (starts : R.StartsWalkTheirType)
    (waiting : ∃ waits, WaitsFormed waits R.prog) (contents : R.StateContentsFit)
    (m : Machine P) (reach : R.At m) :
    R.Reached m ∧ BeginsUnheld R m ∧ R.AgreedRun m ∧ HandlesCountedIn m := by
  have here : R.Reached m := ⟨real, holds, reach, constants, fun w start _ =>
    CountedRuns.facts real holds constants keeps bare exits starts waiting contents _ w start (Nat.lt_succ_self _)⟩
  exact ⟨here, beginsUnheld_of_waits waiting here, CountedRuns.agreed keeps bare exits starts here⟩

/-- The objects atomic statements hold or have begun on live at every machine
of such a run. -/
theorem SeqRun.statementObjectsLive_of_realizes
    (real : R.realizes)
    (holds : R.provesHolds)
    (constants : constantsHeld R.tc R.prog (Machine.start R.code).store = true)
    (keeps : R.RowsKeepHandles) (bare : R.HostValuesHoldNoHandle)
    (exits : R.ExitsWalkTheirType) (starts : R.StartsWalkTheirType)
    (waiting : ∃ waits, WaitsFormed waits R.prog) (contents : R.StateContentsFit) :
    ∀ m, R.At m → m.statementsLive :=
  fun m reach =>
    (SeqRun.reached_of_realizes real holds constants keeps bare exits starts waiting contents m reach).1.statementsLive

/-- The premises of the statements about runs, at a machine of such a run
whose trace has no race. -/
theorem SeqRun.premises_of_realizes (real : R.realizes)
    (holds : R.provesHolds)
    (constants : constantsHeld R.tc R.prog (Machine.start R.code).store = true)
    (keeps : R.RowsKeepHandles) (bare : R.HostValuesHoldNoHandle)
    (exits : R.ExitsWalkTheirType) (starts : R.StartsWalkTheirType)
    (waiting : ∃ waits, WaitsFormed waits R.prog) (contents : R.StateContentsFit)
    (m : Machine P) (reach : R.At m) (clean : ¬ Race m.trace) :
    R.premises m := by
  obtain ⟨here, _, run, _⟩ := SeqRun.reached_of_realizes real holds constants keeps bare exits starts waiting contents m reach
  exact ⟨real, holds, reach, run.agree.1, clean, constants, here.2.2.2.2⟩

end

end Kernel
