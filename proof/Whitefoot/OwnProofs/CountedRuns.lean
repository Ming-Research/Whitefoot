module

public import Whitefoot.ConcurrencyProof.MemberRestrict
public import Whitefoot.ConcurrencyProof.HeldLive
public import Whitefoot.ConcurrencyProof.StrandSteps
public import Whitefoot.OwnProofs.OpenStateRow
public import Whitefoot.OwnProofs.SharedStateTrail
public import Whitefoot.OwnProofs.ReturnStep
public import Whitefoot.OwnProofs.SharesReached
public import Whitefoot.OwnProofs.WaitingAbove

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
a guard or a row reads them or a close receives them. The type of a begin's object at
a machine rests on the types of the handles the machine holds, which the count
carries from the machines before it (`CountSteps.trailed`, `begins_typed`). The count and the life of the objects need one
induction. Each of these two facts at a machine rests on the
other at the machines before it: the count reads that such an object lives
(`SeqRun.Reached`), and such an object lives because its statement is one of
the handles counted and an object with a handle ends its life in no single
step (`HeldLive.All.step`). `SeqRun.Reached` of a machine speaks of every
machine that reaches it, by whatever path, so the induction is not on one path
but on what the strands have taken (`Machine.taken`), which rises at each step.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L4's relation and part L1's machine.
-/

@[expose] public section


namespace Kernel
/-- The source of the first taken launch still has all its answers.
The destination of that launch is outside this restriction. -/
theorem Realized.answersBefore {C P Ty : Type} [Code C P] [PointReading P] {R : Realized C P Ty} {m : Machine P}
    (holds : ProvesHolds R.code R.env R.tc R.pr R.nodeOf R.val) (ordered : NoneTaken m) :
    ∀ u, StrictlyBefore R.code R.env m u → ProvesHoldsAt R.code R.env R.tc R.pr R.nodeOf R.val u := by
  rintro u ⟨reach, v, src, step, rest⟩
  exact holds u fun x hx => ordered x (members_of_reaches reach (.step u v m src step rest) hx)

namespace CountedRuns

open Strands

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty}

omit [DecidableEq Ty] in
private theorem grows {u v : Machine P} (path : R.Passes u v)
    (reach : R.At u) : u.taken ≤ v.taken := by
  induction path with
  | refl => exact Nat.le_refl _
  | step a b d src first _ ih =>
    exact Nat.le_trans (Nat.le_of_lt (reach.taken_lt first)) (ih (reach.tail first))

omit [DecidableEq Ty] in
/-- A machine stepped from before another is reached has taken fewer steps. -/
theorem before_taken {u m : Machine P} (h : R.StrictlyBefore m u) : u.taken < m.taken := by
  obtain ⟨reach, v, src, step, rest⟩ := h
  exact Nat.lt_of_lt_of_le (reach.taken_lt step) (grows rest (reach.tail step))

/-- What `SeqRun.Reached` of a machine gives there: both invariants and the
count. -/
private theorem agreed (keeps : R.RowsKeepHandles) (bare : R.HostValuesHoldNoHandle)
    (exits : R.ExitsWalkTheirType) (starts : R.StartsWalkTheirType) {m : Machine P} (reach : R.Reached m) :
    R.AgreedRun m ∧ HandlesCountedIn m := by
  have run := allAgree_of_agreeing returnAgrees R m reach
  exact ⟨run, (CountSteps.counted keeps bare exits starts reach run).elim StrandCount.Count.counted fun h => h.2.1⟩

/-- A pending receiver supplies a positive node lookup on the projected
stack, even when its original frame is at the end of a member. -/
def ReceiversAt (R : SeqRun C P Ty) (m : Machine P) : Prop :=
  m.ended = none → ∃ H, ∀ y ∈ m.strands, HandleTypes.Delivers R H y

private theorem facts (real : R.realizes)
    (holds : R.provesHolds)
    (constants : constantsHeld R.tc R.prog (Machine.start R.code).store = true)
    (keeps : R.RowsKeepHandles) (quiet : R.HostValuesHoldNoHandle)
    (exits : R.ExitsWalkTheirType) (starts : R.StartsWalkTheirType)
    (waiting : ∃ waits, WaitsFormed waits R.prog) (frozen : R.FrozenValuesFit)
    (rows : R.RowsKeepHandleTypes) (plain : literalsWithoutHandles R.prog = true) :
    ∀ (n : Nat) (m : Machine P), R.At m → m.taken < n →
      R.Arrival m ∧ R.facts m ∧ ReceiversAt R m := by
  intro n
  induction n with
  | zero => exact fun _ _ below => absurd below (Nat.not_lt_zero _)
  | succ n ih =>
    intro m reach below
    have bare : R.ReachedWith (fun _ => True) m := .of_all
      (real.mono (fun _ _ => trivial) (fun _ _ _ _ => trivial)) reach constants fun _ _ _ => trivial
    have passed : ∀ (u v : Machine P) (src : StepSource), R.At u → R.Goes u src v → R.Passes v m →
        u.taken < n ∧ R.Reached u := fun u v src start step rest =>
      have less : u.taken < n := Nat.lt_of_lt_of_le (before_taken ⟨start, v, src, step, rest⟩) (Nat.le_of_lt_succ below)
      ⟨less, SeqRun.ReachedWith.of_all
        (real.mono (fun _ _ => trivial) (fun _ _ _ _ => trivial)) start constants fun w first path =>
        ⟨(ih w first (Nat.lt_of_le_of_lt (grows path first) less)).2.1, holds w⟩⟩
    have past : CountSteps.EvidenceBefore R m := fun u v src start step rest =>
      have here := (passed u v src start step rest).2
      ⟨here, allAgree_of_agreeing returnAgrees R u here, keeps u, exits u, quiet u, starts u⟩
    have types : R.Before R.RowsKeepHandleTypesAt m := fun u _ _ _ _ _ => rows u
    have entry := SeqRun.EntryChecks.of_realizes real reach.start trivial
    have arrival : R.Arrival m := by
      rcases reach.last with rfl | ⟨u, src, before, last⟩
      · exact .initial entry (CountRows.cells_lawful bare) reach
      · have less := (passed u m src before last (.refl _)).1
        exact (ih u before less).1.step past (SeqRun.ReachedOver.arrived bare)
          (capturesKept_of_realizes real trivial) bare.entryNodes last
    obtain ⟨H, trail⟩ := HandleTypes.Trail.of_reaches reach
    have arrived := SeqRun.ReachedOver.arrived bare
    have whole := WholeSharedStates.along entry plain trail arrived past types
    have count := CountSteps.trailed plain trail arrived past types
    have states : R.StatesFitAt m :=
      ⟨fun live _ => whole.guardFit arrival arrived ((count live).typed H rfl),
       OpenStateRow.openFit arrival (frozen m reach) plain past types (rows m) bare waiting (holds m),
       fun live _ => whole.closeFit reach (count live)⟩
    exact ⟨arrival, arrival.facts plain past types (rows m) bare waiting (keeps m) (frozen m reach) states,
      fun live => ⟨H, ((count live).typed H rfl).delivers⟩⟩

/-- State contents and receiver declarations before projection back to the
original machine. Neither is required of the current machine. -/
theorem states (real : R.realizes)
    (holds : R.provesHolds)
    (constants : constantsHeld R.tc R.prog (Machine.start R.code).store = true)
    (keeps : R.RowsKeepHandles) (quiet : R.HostValuesHoldNoHandle)
    (exits : R.ExitsWalkTheirType) (starts : R.StartsWalkTheirType)
    (waiting : ∃ waits, WaitsFormed waits R.prog) (frozen : R.FrozenValuesFit)
    (rows : R.RowsKeepHandleTypes) (plain : literalsWithoutHandles R.prog = true)
    (m : Machine P) (reach : R.At m) : R.StatesFitAt m ∧ ReceiversAt R m :=
  have h := facts real holds constants keeps quiet exits starts waiting frozen rows plain _ m reach (Nat.lt_succ_self _)
  ⟨h.2.1.contents.toStatesFitAt, h.2.2⟩

end CountedRuns

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty}

/-- Every machine a realized run reaches is reached in the sense of part L4's
statements, holds both invariants, as each machine before it, and counts its
handles, where the rows keep the handles, the host takes and gives none, the
exits and starts carry their types' walks, the program says which functions
wait, the rows keep the types of the handles and no literal of the program holds one.
Its other facts about the machines passed are proved, not assumed: that the
objects atomic statements hold live, with the count, and that a statement
begins where its strand holds nothing, on objects of its bindings' types. -/
theorem SeqRun.reached_of_realizes (real : R.realizes)
    (holds : R.provesHolds)
    (constants : constantsHeld R.tc R.prog (Machine.start R.code).store = true)
    (keeps : R.RowsKeepHandles) (bare : R.HostValuesHoldNoHandle)
    (exits : R.ExitsWalkTheirType) (starts : R.StartsWalkTheirType)
    (waiting : ∃ waits, WaitsFormed waits R.prog) (_contents : R.StateContentsFit) (frozen : R.FrozenValuesFit)
    (rows : R.RowsKeepHandleTypes) (plain : literalsWithoutHandles R.prog = true)
    (m : Machine P) (reach : R.At m) :
    R.Reached m ∧ BeginsUnheld R m ∧ R.AgreedRun m ∧ HandlesCountedIn m := by
  have here : R.Reached m := SeqRun.ReachedWith.of_all
    (real.mono (fun _ _ => trivial) (fun _ _ _ _ => trivial)) reach constants fun w start _ =>
    ⟨(CountedRuns.facts real holds constants keeps bare exits starts waiting frozen rows plain _ w start
      (Nat.lt_succ_self _)).2.1, holds w⟩
  exact ⟨here, beginsUnheld_of_waits waiting here, CountedRuns.agreed keeps bare exits starts here⟩

/-- The objects atomic statements hold or have begun on live at every machine
of such a run. -/
theorem SeqRun.statementObjectsLive_of_realizes
    (real : R.realizes)
    (holds : R.provesHolds)
    (constants : constantsHeld R.tc R.prog (Machine.start R.code).store = true)
    (keeps : R.RowsKeepHandles) (bare : R.HostValuesHoldNoHandle)
    (exits : R.ExitsWalkTheirType) (starts : R.StartsWalkTheirType)
    (waiting : ∃ waits, WaitsFormed waits R.prog) (contents : R.StateContentsFit) (frozen : R.FrozenValuesFit)
    (rows : R.RowsKeepHandleTypes) (plain : literalsWithoutHandles R.prog = true) :
    ∀ m, R.At m → m.statementsLive :=
  fun m reach =>
    (SeqRun.reached_of_realizes real holds constants keeps bare exits starts waiting contents frozen rows plain m reach).1.statementsLive

/-- The premises of the statements about runs, at a machine of such a run
whose trace has no race. -/
theorem SeqRun.premises_of_realizes (real : R.realizes)
    (holds : R.provesHolds)
    (constants : constantsHeld R.tc R.prog (Machine.start R.code).store = true)
    (keeps : R.RowsKeepHandles) (bare : R.HostValuesHoldNoHandle)
    (exits : R.ExitsWalkTheirType) (starts : R.StartsWalkTheirType)
    (waiting : ∃ waits, WaitsFormed waits R.prog) (contents : R.StateContentsFit) (frozen : R.FrozenValuesFit)
    (rows : R.RowsKeepHandleTypes) (plain : literalsWithoutHandles R.prog = true)
    (m : Machine P) (reach : R.At m) (clean : ¬ Race m.trace) :
    R.premises m := by
  obtain ⟨here, _, run, _⟩ :=
    SeqRun.reached_of_realizes real holds constants keeps bare exits starts waiting contents frozen rows plain m reach
  exact .of_realizes real holds reach run.agree.1 clean constants here.passedFacts

end

end Kernel
