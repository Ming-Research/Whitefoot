import Whitefoot.ConcurrencyProof.MemberRestrict
import Whitefoot.ConcurrencyProof.HeldLive
import Whitefoot.ConcurrencyProof.StrandSteps
import Whitefoot.OwnProofs.Arrivals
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
`outsideState_of_unheld`), from which functions the program lets wait, a
begin names each object at the type it was created with (`HandleTypes.begin_typed`),
bindings of one frame that name one object are declared alike
(`HandleTypes.names_alike`),
the word of each cell with a handle in the store is there
(`HandleTypes.words_there`), and the states of the objects fit their types where
a guard or a row reads them, which is a premise (`StateContentsFit`). The type of a begin's object at
a machine rests on the types of the handles the machine holds, which the count
carries from the machines before it (`CountSteps.trailed`, `begins_typed`). The count and the life of the objects need one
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
/-- The source of the first taken launch still has all its answers.
The destination of that launch is outside this restriction. -/
theorem Realized.answersBefore {C P Ty : Type} [Code C P] {R : Realized C P Ty} {m : Machine P}
    (holds : ProvesHolds R.code R.env R.tc R.pr R.nodeOf R.val) (ordered : NoneTaken m) :
    R.Before R.AnswersAt m := by
  intro u v src reach step rest
  exact holds u fun x hx => ordered x (members_of_reaches reach (.step u v m src step rest) hx)

namespace CountedRuns

open Strands

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}

omit [DecidableEq Ty] in
/-- A machine stepped from before another is reached has taken fewer steps. -/
theorem before_taken {u m : Machine P} (h : StrictlyBefore R.code R.env m u) : u.taken < m.taken := by
  obtain ⟨reach, v, src, step, rest⟩ := h
  exact Nat.lt_of_lt_of_le (StrandSteps.taken_lt reach step) (StrandSteps.taken_le (reach.tail step) rest)

/-- What `Realized.Reached` of a machine gives there: both invariants and the
count. -/
private theorem agreed (keeps : RowsKeepHandles R) (bare : HostValuesHoldNoHandle R)
    (exits : ExitsWalkTheirType R) (starts : StartsWalkTheirType R) {m : Machine P} (reach : R.Reached m) :
    R.AgreedRun m ∧ HandlesCountedIn m := by
  have run := allAgree_of_agreeing returnAgrees R m reach
  exact ⟨run, (CountSteps.counted keeps bare exits starts reach run).elim StrandCount.Count.counted fun h => h.2.1⟩

private theorem facts (real : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
    (holds : FrameAnswersThroughout R.code R.env R.tc R.pr R.nodeOf R.val)
    (constants : constantsHeld R.tc R.prog (Machine.start R.code).store = true)
    (keeps : RowsKeepHandles R) (quiet : HostValuesHoldNoHandle R)
    (exits : ExitsWalkTheirType R) (starts : StartsWalkTheirType R)
    (waiting : ∃ waits, WaitsFormed waits R.prog) (contents : StateContentsFit R) (frozen : FrozenValuesFit R)
    (rows : RowsKeepHandleTypes R) (plain : literalsWithoutHandles R.prog = true) :
    ∀ (n : Nat) (m : Machine P), Reaches R.code R.env (Machine.start R.code) m → m.taken < n →
      R.facts m := by
  intro n
  induction n with
  | zero => exact fun _ _ below => absurd below (Nat.not_lt_zero _)
  | succ n ih =>
    intro m reach below
    have bare : R.ReachedWith (fun _ => True) m := .of_all
      (real.mono (fun _ _ => trivial) (fun _ _ _ _ => trivial)) reach constants fun _ _ _ => trivial
    have passed : ∀ (u v : Machine P) (src : StepSource), Reaches R.code R.env (Machine.start R.code) u →
        stepAt R.code R.env u src = some v → Reaches R.code R.env v m → u.taken < n ∧ R.Reached u :=
      fun u v src start step rest =>
        have less : u.taken < n := Nat.lt_of_lt_of_le (before_taken ⟨start, v, src, step, rest⟩) (Nat.le_of_lt_succ below)
        ⟨less, Realized.ReachedWith.of_all
          (real.mono (fun _ _ => trivial) (fun _ _ _ _ => trivial)) start constants fun w first path =>
          ⟨ih w first (Nat.lt_of_le_of_lt (StrandSteps.taken_le first path) less), holds w⟩⟩
    have past : CountSteps.EvidenceBefore R m := fun u v src start step rest =>
      have here := (passed u v src start step rest).2
      ⟨here, allAgree_of_agreeing returnAgrees R u here, keeps u, exits u, quiet u, starts u⟩
    have types : R.Before (RowsKeepHandleTypesAt R) m := fun u _ _ _ _ _ => rows u
    refine ⟨?_, outsideState_of_unheld (beginsUnheld_of_waits waiting bare) bare,
      ⟨contents m reach, begins_typed plain past types (rows m) bare⟩,
      frozen m reach, handles_on_arrival plain past types (Realized.ReachedOver.arrived bare), row_handles (keeps m) bare,
      words_on_arrival plain past types (Realized.ReachedOver.arrived bare), bindings_alike plain past types (rows m) bare⟩
    rcases reach.last with rfl | ⟨u, src, before, last⟩
    · exact HeldLive.All.initial R.code
    · obtain ⟨less, here⟩ := passed u m src before last (.refl _)
      exact HeldLive.All.step (ih u before less).statementsLive (OtherStep.Inv.path before (OtherStep.Inv.start R.code))
        (agreed keeps quiet exits starts here).2 last

end CountedRuns

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}

/-- Every machine a realized run reaches is reached in the sense of part L4's
statements, holds both invariants, as each machine before it, and counts its
handles, where the rows keep the handles, the host takes and gives none, the
exits and starts carry their types' walks, the program says which functions
wait, the states of the objects fit their types where a statement reads them,
the rows keep the types of the handles and no literal of the program holds one.
Its other facts about the machines passed are proved, not assumed: that the
objects atomic statements hold live, with the count, and that a statement
begins where its strand holds nothing, on objects of its bindings' types. -/
theorem reached_of_realizes (real : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
    (holds : FrameAnswersThroughout R.code R.env R.tc R.pr R.nodeOf R.val)
    (constants : constantsHeld R.tc R.prog (Machine.start R.code).store = true)
    (keeps : RowsKeepHandles R) (bare : HostValuesHoldNoHandle R)
    (exits : ExitsWalkTheirType R) (starts : StartsWalkTheirType R)
    (waiting : ∃ waits, WaitsFormed waits R.prog) (contents : StateContentsFit R) (frozen : FrozenValuesFit R)
    (rows : RowsKeepHandleTypes R) (plain : literalsWithoutHandles R.prog = true)
    (m : Machine P) (reach : Reaches R.code R.env (Machine.start R.code) m) :
    R.Reached m ∧ BeginsUnheld R m ∧ R.AgreedRun m ∧ HandlesCountedIn m := by
  have here : R.Reached m := Realized.ReachedWith.of_all
    (real.mono (fun _ _ => trivial) (fun _ _ _ _ => trivial)) reach constants fun w start _ =>
    ⟨CountedRuns.facts real holds constants keeps bare exits starts waiting contents frozen rows plain _ w start
      (Nat.lt_succ_self _), holds w⟩
  exact ⟨here, beginsUnheld_of_waits waiting here, CountedRuns.agreed keeps bare exits starts here⟩

/-- The objects atomic statements hold or have begun on live at every machine
of such a run. -/
theorem statementObjectsLive_of_realizes
    (real : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
    (holds : FrameAnswersThroughout R.code R.env R.tc R.pr R.nodeOf R.val)
    (constants : constantsHeld R.tc R.prog (Machine.start R.code).store = true)
    (keeps : RowsKeepHandles R) (bare : HostValuesHoldNoHandle R)
    (exits : ExitsWalkTheirType R) (starts : StartsWalkTheirType R)
    (waiting : ∃ waits, WaitsFormed waits R.prog) (contents : StateContentsFit R) (frozen : FrozenValuesFit R)
    (rows : RowsKeepHandleTypes R) (plain : literalsWithoutHandles R.prog = true) :
    StatementObjectsLive (P := P) R.code R.env :=
  fun m reach =>
    (reached_of_realizes real holds constants keeps bare exits starts waiting contents frozen rows plain m reach).1.statementsLive

/-- The premises of the statements about runs, at a machine of such a run
whose trace has no race. -/
theorem premises_of_realizes (real : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
    (holds : FrameAnswersThroughout R.code R.env R.tc R.pr R.nodeOf R.val)
    (constants : constantsHeld R.tc R.prog (Machine.start R.code).store = true)
    (keeps : RowsKeepHandles R) (bare : HostValuesHoldNoHandle R)
    (exits : ExitsWalkTheirType R) (starts : StartsWalkTheirType R)
    (waiting : ∃ waits, WaitsFormed waits R.prog) (contents : StateContentsFit R) (frozen : FrozenValuesFit R)
    (rows : RowsKeepHandleTypes R) (plain : literalsWithoutHandles R.prog = true)
    (m : Machine P) (reach : Reaches R.code R.env (Machine.start R.code) m) (clean : ¬ Race m.trace) :
    R.premises m := by
  obtain ⟨here, _, run, _⟩ :=
    reached_of_realizes real holds constants keeps bare exits starts waiting contents frozen rows plain m reach
  exact .of_realizes real holds reach run.agree.1 clean constants here.passedFacts

/-- Discharge the run-specific condition from a proof of the general
frozen-content statement, using only the other run inputs. -/
theorem premises_of_frozen_contents (fit : FrozenContentsFitOfRealization) (real : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
    (holds : FrameAnswersThroughout R.code R.env R.tc R.pr R.nodeOf R.val)
    (constants : constantsHeld R.tc R.prog (Machine.start R.code).store = true)
    (keeps : RowsKeepHandles R) (bare : HostValuesHoldNoHandle R)
    (exits : ExitsWalkTheirType R) (starts : StartsWalkTheirType R)
    (waiting : ∃ waits, WaitsFormed waits R.prog) (contents : StateContentsFit R)
    (rows : RowsKeepHandleTypes R) (plain : literalsWithoutHandles R.prog = true)
    (m : Machine P) (reach : Reaches R.code R.env (Machine.start R.code) m) (clean : ¬ Race m.trace) :
    R.premises m :=
  premises_of_realizes real holds constants keeps bare exits starts waiting contents
    (fit C P Ty R real holds constants keeps bare exits starts waiting contents rows plain)
    rows plain m reach clean

end

end Kernel
