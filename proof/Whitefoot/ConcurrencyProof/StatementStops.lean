module

public import Whitefoot.ConcurrencyProof.SourceStops
public import Whitefoot.ConcurrencyProof.StepHistory
public import Whitefoot.OwnProofs.GuardReads
public import Whitefoot.OwnProofs.HandleStops
public import Whitefoot.OwnProofs.WholeRuns
public import Whitefoot.SourceGuards

/-!
# No strand is stuck where an atomic statement begins or at its guard

An atomic statement begins where its strand holds no object: no function that
begins one is called inside another, which chapter 7's bodies say of
themselves (`WaitsFormed`), and a strand of a run they realize holds what its
own statements took (`BeginsUnheld`). It names each of its objects by a handle
its row leaves in the store, and the count of handles says that such an object
exists and has a handle that has not ended. So no reason of a beginning is one a
strand is stuck for, nor is a self-tail call inside an atomic block, which no
row of an accepted source gives (`RowStands`, `statementStops_never`).

A guard is evaluated once its strand owes nothing. It makes reads alone, since
the source is accepted, reads no one-word cell before the statement's point,
since no row gives it one, and none at the point, since every place it reads
lies at a binding, a constant or a root a reference may select
(`guardReadsDefined`). So none of the three reasons of a guard is one a strand
is stuck for (`guardStops_never`).

Both are said of an execution that launches no parallel group
(`Realized.MemberFree`). #2253 owes them where members run in order
(`InOrderGroupsGiveFacts`), and #2118 where a launch takes a site's permission
(`OverlappedGroupsGiveFacts`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine and part L4's relation.
-/

@[expose] public section


namespace Kernel
namespace StatementStops

open HandleStops HandleCount

/-- A test that makes reads alone, each defined, is stuck for none of the
reasons of a guard. -/
theorem reads_only {holding : List ObjId} {s : Store} {why : String} :
    ∀ (t : Test) {acc : List Access}, t.OnlyReads → t.ReadsDefined holding s →
      evalTest holding t s acc = .error why → why ∉ guardStops := by
  intro t
  induction t with
  | read p k ih =>
    intro acc only reads stuck
    obtain ⟨cell, h, defined, get, rest⟩ := reads
    cases root : p.root with
    | word w => exact absurd root (cell w)
    | _ =>
      simp only [evalTest, root, defined, get] at stuck
      exact ih h (only h) rest stuck
  | result b =>
    intro acc _ _ stuck
    simp [evalTest] at stuck
  | outside w =>
    intro acc only _ stuck
    simp only [evalTest, Except.error.injEq] at stuck
    subst stuck
    exact only

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {m : Machine P} {s : StrandId}
  {st : Strand P} {f : Frame P} {callers : List (Frame P)} {store : Store} {evs : List RowEvent} {o : ObjId}
  {hd : Atomic} {n : P} {why : String}

omit [Code C P] in
/-- The store holds a handle of each object an atomic statement names after the
row that begins it. -/
theorem begin_names {R : SeqRun C P Ty} {fn j : Nat} {b : Body Ty} {node : Node Ty} {a : AState Ty}
    (J : CountRows.Judged R m f store (.atomicBegin o hd n) fn j b node a) {i : ObjId} (hi : i ∈ hd.held o) :
    ∃ q, store.get? q = some (.owned (.handle i)) := by
  have hc := J.control
  unfold controlMatches at hc
  generalize nodeReleases _ a node.evs = pair at hc
  obtain ⟨rels, ends⟩ := pair
  have hk := (Bool.and_eq_true_iff.mp hc).2
  split at hk
  · rename_i x h g _
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    obtain ⟨⟨⟨_, target⟩, len, beside⟩, _⟩ := hk
    rcases Atomic.mem_held.mp hi with rfl | mem
    · obtain ⟨l, _, names⟩ := List.any_eq_true.mp target
      split at names
      · exact ⟨_, eq_of_beq names⟩
      · cases names
    · obtain ⟨⟨y, q⟩, _, both⟩ := zip_of_right len mem
      have named := List.all_eq_true.mp beside _ both
      simp only [Bool.and_eq_true] at named
      obtain ⟨l, _, names⟩ := List.any_eq_true.mp named.2
      split at names
      · exact ⟨_, eq_of_beq names⟩
      · cases names
  · cases hk

/-- A statement begins outside every other, on objects that have a handle. -/
theorem begins {R : SeqRun C P Ty} (keeps : R.RowsKeepHandles) (bare : R.HostValuesHoldNoHandle)
    (exits : R.ExitsWalkTheirType) (starts : R.StartsWalkTheirType)
    (reach : R.Reached m) (run : R.AgreedRun m) (unheld : BeginsUnheld R m) (running : R.Running m s st f)
    (frames : st.frames = f :: callers)
    (ran : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] = .ok store evs (.atomicBegin o hd n)) :
    st.reach.holding = [] ∧
      ∀ w, beginStatements (m.afterRow st.id store evs) st.id (hd.held o) ≠ .error w := by
  obtain rfl : st.id = s := ExitOthers.strand_id running.2.2.1
  have count : StrandCount.Count R (fun _ => 0) m := by
    rcases CountSteps.counted keeps bare exits starts reach run with count | ⟨ended, _⟩
    · exact count
    · rw [running.2.1] at ended
      cases ended
  have same : StatementBindings.Back R m m :=
    ⟨fun y hy c hc => .inl (.self hy hc), fun _ _ h => .inl h⟩
  obtain ⟨fn, j, b, node, T⟩ := CountSteps.row_taken (hist' := none) (keeps m)
    (StrandJoins.reached_joins starts reach) reach run count
    (fun _ h => by cases h) same running frames ran
  obtain ⟨_, _, _, _, _, J⟩ := CountRows.judged T.reach T.running T.res
  have held : st.holding = [] := unheld st.id st f running store evs o hd n ran
  have shape := (reached_strands reach.1 reach.2.2.1).2.2 st (List.mem_of_find?_eq_some running.2.2.1)
  refine ⟨by simp [Strand.reach, held, shape.within], fun w failed => ?_⟩
  obtain ⟨n', fine⟩ := beginStatementsOk (m := m.afterRow st.id store evs) (s := st.id) (os := hd.held o) fun i hi => by
    obtain ⟨q, get⟩ := begin_names J hi
    obtain ⟨ob, found, pos⟩ := named_object T List.count_nil get
    simpa [Machine.outstanding, found] using pos
  rw [fine] at failed
  cases failed

section Runs
open Realized

variable [PointReading P] {R : Realized C P Ty} {G : P → Prop} (free : R.MemberFree) (rows : RowsSettle R.code G)
  (real : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
  (holds : ProvesHolds R.code R.env R.tc R.pr R.nodeOf R.val)
  (constants : constantsHeld R.tc R.prog (Machine.start R.code : Machine P).store = true)
  (keeps : RowsKeepHandles R) (bare : HostValuesHoldNoHandle R)
  (exits : ExitsWalkTheirType R) (starts : StartsWalkTheirType R)
  (waiting : ∃ waits, WaitsFormed waits R.prog) (contents : StateContentsFit R) (frozen : FrozenValuesFit R)
  (types : RowsKeepHandleTypes R) (plain : literalsWithoutHandles R.prog = true)
include free rows real holds constants keeps bare exits starts waiting contents frozen types plain

/-- SHARE-2: no strand is stuck where an atomic statement begins. -/
theorem statementStops_never (reach : Reaches R.code R.env (Machine.start R.code) m)
    (h : stepStrand R.code R.env m s = .stop (.stuck why)) : why ∉ statementStops := by
  obtain ⟨here, unheld, run, _⟩ :=
    reached_of_realizes free real holds constants keeps bare exits starts waiting contents frozen types plain m reach
  rcases SourceStops.stopped rows reach h with fine | stop
  · exact fun mem => fine.2 (List.mem_append_left _ (List.mem_append_left _ mem))
  · cases stop with
    | beginning running frames ran at_ _ =>
      obtain ⟨none_, runs⟩ := begins (R := R.run) (run_rowsKeepHandles free keeps) (run_hostValues free bare)
        (run_exits free exits) (run_starts free starts) here run unheld (run_running.mpr running) frames ran
      exact fun _ => at_.elim (fun held => held none_) (runs _)
    | leaving _ _ _ _ left_ => rcases left_ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide +kernel
    | member _ eq | joining _ _ _ _ eq | received _ _ _ _ _ _ _ eq =>
      subst eq
      decide +kernel
    | guard _ _ _ _ _ _ _ mem =>
      have apart : ∀ r ∈ guardStops, r ∉ statementStops := by decide +kernel
      exact apart why mem
    | reducing _ _ _ _ _ mem =>
      have apart : ∀ r ∈ reduceStops, r ∉ statementStops := by decide +kernel
      exact apart why mem

/-- SHARE-2 and SHARE-3: no strand is stuck at the guard of an atomic
statement, where the code's guards only read. -/
theorem guardStops_never (headers : HeadersMatchTheirStatements R)
    (named : programPlacesNamed R.tc R.pr R.prog = true)
    (guards : ∀ pt act, RowFinishes Control.GuardReads (Code.rowAt R.code pt act))
    (reach : Reaches R.code R.env (Machine.start R.code) m)
    (h : stepStrand R.code R.env m s = .stop (.stuck why)) : why ∉ guardStops := by
  obtain ⟨here, _⟩ :=
    reached_of_realizes free real holds constants keeps bare exits starts waiting contents frozen types plain m reach
  rcases SourceStops.stopped rows reach h with fine | stop
  · exact fun mem => fine.2 (List.mem_append_left _ (List.mem_append_right _ mem))
  · cases stop with
    | beginning _ _ _ _ mem =>
      have apart : ∀ r ∈ statementStops, r ∉ guardStops := by decide +kernel
      exact apart why mem
    | reducing _ _ _ _ _ mem =>
      have apart : ∀ r ∈ reduceStops, r ∉ guardStops := by decide +kernel
      exact apart why mem
    | leaving _ _ _ _ left_ => rcases left_ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide +kernel
    | member _ eq | joining _ _ _ _ eq | received _ _ _ _ _ _ _ eq =>
      subst eq
      decide +kernel
    | @guard st o hd seen next live found due mode words alone test _ =>
      obtain ⟨_, _, _, _, f, callers, _, _, _, _, ran, frames⟩ :=
        StepHistory.beganAt reach s st o hd seen next found mode
      have only : ∀ vs, (hd.test vs).OnlyReads := own_execRow_finishes _ (guards f.point f.act) ran.row
      exact reads_only _ (only _) (guardReadsDefined C P Ty R.run m s st f callers o hd seen next here
        (run_headers free headers) named live run_calm found due mode (by simp [words]) alone frames) test

end Runs

end StatementStops
end Kernel
