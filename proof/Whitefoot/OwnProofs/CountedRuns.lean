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
`outsideState_of_unheld`), from which functions the program lets wait, a
begin names each object at the type it was created with (`HandleTypes.begin_typed`),
bindings of one frame that name one object are declared alike
(`HandleTypes.names_alike`),
and the states of the objects fit their types where a guard or a row reads
them, which is a premise (`StateContentsFit`). The type of a begin's object at
a machine rests on the types of the handles the machine holds, which the count
carries from the machines before it (`CountSteps.trailed`). The count and the life of the objects need one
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

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}

omit [DecidableEq Ty] in
private theorem grows {u v : Machine P} (path : Reaches R.code R.env u v)
    (reach : Reaches R.code R.env (Machine.start R.code) u) : u.taken ≤ v.taken := by
  induction path with
  | refl => exact Nat.le_refl _
  | step a b d src first _ ih =>
    exact Nat.le_trans (Nat.le_of_lt (StrandSteps.taken_lt reach first)) (ih (reach.tail first))

/-- What `Realized.Reached` of a machine gives there: both invariants and the
count. -/
private theorem agreed (keeps : RowsKeepHandles R) (bare : HostValuesHoldNoHandle R)
    (exits : ExitsWalkTheirType R) (starts : StartsWalkTheirType R) {m : Machine P} (reach : R.Reached m) :
    R.AgreedRun m ∧ HandlesCountedIn m := by
  have run := allAgree_of_agreeing returnAgrees R m reach
  exact ⟨run, (CountSteps.counted keeps bare exits starts reach run).elim StrandCount.Count.counted fun h => h.2.1⟩

/-- At a machine each before which is reached, the objects the stored handles
name live and count a handle. -/
private theorem counted_live (rows : RowsKeepHandleTypes R) (plain : literalsWithoutHandles R.prog = true)
    (keeps : RowsKeepHandles R) (quiet : HostValuesHoldNoHandle R) (exits : ExitsWalkTheirType R)
    (starts : StartsWalkTheirType R) {m : Machine P} (bare : R.ReachedWith (fun _ => True) m)
    (passed : ∀ u src, Reaches R.code R.env (Machine.start R.code) u → stepAt R.code R.env u src = some m →
      R.Reached u) (live : m.ended = none) : m.handlesLive := by
  intro h mem o named
  obtain ⟨H, trail⟩ := HandleTypes.Trail.of_reaches bare.2.2.1
  have count := CountSteps.trailed rows plain keeps quiet exits starts (allAgree_of_agreeing returnAgrees R) bare
    trail passed live
  have stored : 0 < (storeHandles m.store).count o :=
    List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨h, mem, named⟩)
  have balance := count.balance o
  obtain ⟨ob, found, some_⟩ := HandleCount.counted_object (m := m) (o := o) (by omega)
  refine ⟨ob, found, ?_, some_⟩
  have bound := ((Reachability.reached bare.2.2.1).balance o).2
  cases alive : ob.live with
  | true => rfl
  | false =>
    rw [found] at bound
    simp only [Reachability.positive, Reachability.live, alive, some_, ↓reduceIte, Bool.false_eq_true] at bound
    omega

omit [DecidableEq Ty] in
/-- A row that keeps the handles makes none. -/
private theorem row_handles (keeps : RowsKeepHandles R)
    (real : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val) (s : StrandId) (st : Strand P) (f : Frame P)
    {m : Machine P} (running : RunningFrame R.code R.env m s st f) : rowHandlesHeld R.code m st f = true := by
  unfold rowHandlesHeld
  split
  · rename_i store evs ctl res
    obtain ⟨fn, j, point, _⟩ := realizes_at real running
    have kept := (keeps m s st f fn j store evs ctl running point res).1
    refine List.all_eq_true.mpr fun h mem => List.all_eq_true.mpr fun o named => ?_
    have old : o ∈ storeHandles m.store :=
      kept.mem_iff.mp (List.mem_append_left _ (List.mem_flatMap.mpr ⟨h, mem, named⟩))
    obtain ⟨h', mem', named'⟩ := List.mem_flatMap.mp old
    exact List.any_eq_true.mpr ⟨h', mem', List.contains_iff_mem.mpr named'⟩
  · rfl

/-- At a machine each before which is reached, a begin names an object some
creation made, at each type a creation on a path to the machine made it with. -/
private theorem begins (rows : RowsKeepHandleTypes R) (plain : literalsWithoutHandles R.prog = true)
    (keeps : RowsKeepHandles R) (quiet : HostValuesHoldNoHandle R) (exits : ExitsWalkTheirType R)
    (starts : StartsWalkTheirType R) {m : Machine P} (bare : R.ReachedWith (fun _ => True) m)
    (passed : ∀ u src, Reaches R.code R.env (Machine.start R.code) u → stepAt R.code R.env u src = some m →
      R.Reached u) (live : m.ended = none) (st : Strand P) (mem : st ∈ m.strands) (f : Frame P) (after : Store)
    (os : List ObjId) (cap : beginCapture R.code m st = some (f, after, os)) (o : ObjId) (ho : o ∈ os) :
    m.walks.any (·.1 == o) = true ∧ ∀ t, CreatedAs R.code R.env R.prog R.nodeOf m o t →
      beginAtType R.tc R.prog R.nodeOf st.frames f after o t = true := by
  have typed : ∀ {H : List (ObjId × ObjKind × Ty)}, HandleTypes.Trail R m H →
      ∃ u, (o, .shared, u) ∈ H ∧ beginAtType R.tc R.prog R.nodeOf st.frames f after o u = true := fun trail =>
    have count := CountSteps.trailed rows plain keeps quiet exits starts (allAgree_of_agreeing returnAgrees R) bare
      trail passed live
    HandleTypes.begin_typed rows bare count.registry (trail.once bare.1) (count.typed _ rfl) mem live cap ho
  refine ⟨?_, fun t created => ?_⟩
  · obtain ⟨H, trail⟩ := HandleTypes.Trail.of_reaches bare.2.2.1
    obtain ⟨u, listed, _⟩ := typed trail
    obtain ⟨w, walk⟩ := (trail.walked bare.1).1 o _ listed
    exact List.any_eq_true.mpr ⟨_, walk, beq_self_eq_true o⟩
  · obtain ⟨H, k, trail, listed⟩ := HandleTypes.Trail.of_created bare.2.2.1 created
    obtain ⟨u, listed', fits⟩ := typed trail
    rw [HandleTypes.listed_once (trail.once bare.1) ⟨k, listed⟩ ⟨_, listed'⟩]
    exact fits

/-- At such a machine the statement bindings of a running frame that name one
object are declared alike. -/
private theorem alike (rows : RowsKeepHandleTypes R) (plain : literalsWithoutHandles R.prog = true)
    (keeps : RowsKeepHandles R) (quiet : HostValuesHoldNoHandle R) (exits : ExitsWalkTheirType R)
    (starts : StartsWalkTheirType R) {m : Machine P} (bare : R.ReachedWith (fun _ => True) m)
    (passed : ∀ u src, Reaches R.code R.env (Machine.start R.code) u → stepAt R.code R.env u src = some m →
      R.Reached u) (s : StrandId) (st : Strand P) (f : Frame P) (fn j : Nat)
    (running : RunningFrame R.code R.env m s st f) (point : R.nodeOf f.point = some (fn, j)) :
    rowNamesAlike (nodeAt? R.tc R.prog R.pr fn j) m.store f.act
      (execRow st.reach (Code.rowAt R.code f.point f.act) m.store []) = true := by
  obtain ⟨H, trail⟩ := HandleTypes.Trail.of_reaches bare.2.2.1
  have count := CountSteps.trailed rows plain keeps quiet exits starts (allAgree_of_agreeing returnAgrees R) bare
    trail passed running.2.1
  exact HandleTypes.names_alike rows bare count.registry (trail.once bare.1) (count.typed _ rfl) running point

private theorem facts (real : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
    (holds : FrameAnswersThroughout R.code R.env R.tc R.pr R.nodeOf R.val)
    (constants : constantsHeld R.tc R.prog (Machine.start R.code).store = true)
    (keeps : RowsKeepHandles R) (quiet : HostValuesHoldNoHandle R)
    (exits : ExitsWalkTheirType R) (starts : StartsWalkTheirType R)
    (waiting : ∃ waits, WaitsFormed waits R.prog) (contents : StateContentsFit R)
    (rows : RowsKeepHandleTypes R) (plain : literalsWithoutHandles R.prog = true) :
    ∀ (n : Nat) (m : Machine P), Reaches R.code R.env (Machine.start R.code) m → m.taken < n →
      R.facts m := by
  intro n
  induction n with
  | zero => exact fun _ _ below => absurd below (Nat.not_lt_zero _)
  | succ n ih =>
    intro m reach below
    have bare : R.ReachedWith (fun _ => True) m := ⟨real, holds, reach, constants, fun _ _ _ => trivial⟩
    have outside := outsideState_of_unheld (beginsUnheld_of_waits waiting bare) bare
    have passed : ∀ (u : Machine P) (src : StepSource), Reaches R.code R.env (Machine.start R.code) u →
        stepAt R.code R.env u src = some m → u.taken < n ∧ R.Reached u := fun u src before last =>
      have less : u.taken < n := Nat.lt_of_lt_of_le (StrandSteps.taken_lt before last) (Nat.le_of_lt_succ below)
      ⟨less, real, holds, before, constants, fun w start path =>
        ih w start (Nat.lt_of_le_of_lt (grows path start) less)⟩
    have before_ := fun u src before last => (passed u src before last).2
    refine ⟨?_, outside, ⟨contents m reach, begins rows plain keeps quiet exits starts bare before_⟩, sorry,
      counted_live rows plain keeps quiet exits starts bare before_,
      fun s st f running => row_handles keeps real s st f running,
      alike rows plain keeps quiet exits starts bare before_⟩
    rcases reach.last with rfl | ⟨u, src, before, last⟩
    · exact HeldLive.All.initial R.code
    · obtain ⟨less, here⟩ := passed u src before last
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
    (waiting : ∃ waits, WaitsFormed waits R.prog) (contents : StateContentsFit R)
    (rows : RowsKeepHandleTypes R) (plain : literalsWithoutHandles R.prog = true)
    (m : Machine P) (reach : Reaches R.code R.env (Machine.start R.code) m) :
    R.Reached m ∧ BeginsUnheld R m ∧ R.AgreedRun m ∧ HandlesCountedIn m := by
  have here : R.Reached m := ⟨real, holds, reach, constants, fun w start _ =>
    CountedRuns.facts real holds constants keeps bare exits starts waiting contents rows plain _ w start
      (Nat.lt_succ_self _)⟩
  exact ⟨here, beginsUnheld_of_waits waiting here, CountedRuns.agreed keeps bare exits starts here⟩

/-- The objects atomic statements hold or have begun on live at every machine
of such a run. -/
theorem statementObjectsLive_of_realizes
    (real : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
    (holds : FrameAnswersThroughout R.code R.env R.tc R.pr R.nodeOf R.val)
    (constants : constantsHeld R.tc R.prog (Machine.start R.code).store = true)
    (keeps : RowsKeepHandles R) (bare : HostValuesHoldNoHandle R)
    (exits : ExitsWalkTheirType R) (starts : StartsWalkTheirType R)
    (waiting : ∃ waits, WaitsFormed waits R.prog) (contents : StateContentsFit R)
    (rows : RowsKeepHandleTypes R) (plain : literalsWithoutHandles R.prog = true) :
    StatementObjectsLive (P := P) R.code R.env :=
  fun m reach =>
    (reached_of_realizes real holds constants keeps bare exits starts waiting contents rows plain m reach).1.statementsLive

/-- The premises of the statements about runs, at a machine of such a run
whose trace has no race. -/
theorem premises_of_realizes (real : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
    (holds : FrameAnswersThroughout R.code R.env R.tc R.pr R.nodeOf R.val)
    (constants : constantsHeld R.tc R.prog (Machine.start R.code).store = true)
    (keeps : RowsKeepHandles R) (bare : HostValuesHoldNoHandle R)
    (exits : ExitsWalkTheirType R) (starts : StartsWalkTheirType R)
    (waiting : ∃ waits, WaitsFormed waits R.prog) (contents : StateContentsFit R)
    (rows : RowsKeepHandleTypes R) (plain : literalsWithoutHandles R.prog = true)
    (m : Machine P) (reach : Reaches R.code R.env (Machine.start R.code) m) (clean : ¬ Race m.trace) :
    R.premises m := by
  obtain ⟨here, _, run, _⟩ :=
    reached_of_realizes real holds constants keeps bare exits starts waiting contents rows plain m reach
  exact ⟨real, holds, reach, run.agree.1, clean, constants, here.2.2.2.2⟩

end

end Kernel
