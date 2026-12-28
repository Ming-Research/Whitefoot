import Whitefoot.FirstCaseRealizes
import Whitefoot.OwnProofs.Arrivals
import Whitefoot.OwnProofs.CountedRuns

/-!
# The joint count takes no liveness premise

`reached_of_realizes` is applied from the realization, the answers, the
constants, the four facts of the rows, that the host's values hold no handle,
which functions wait, the literals and the fit of the states' contents alone:
nothing says beforehand that the objects atomic statements hold live, that a
strand that begins one holds nothing, or that a begin names its object at the
type it was created with. Applied to the first case, it leaves the four facts
of the rows (#1225) and the one of the host's values: the walk and the program
give the rest.

The other examples take one step at a time. Maps of the first case's nodes cut
after node 0 and after node 1 show that agreement at a machine asks nothing of
its own row, and the start of the child, that it asks nothing of the child's
or of the begin its parent stands at. The count of handles, with and without
their creation types, is had at the same arrivals from the same steps.
-/

namespace OwnFixture

open Kernel

/-- Restrict the proof's map without changing the code the machine runs. -/
private def throughNode (last : Nat) : Realized SourceCodeK SourcePt String :=
  { firstCaseRun firstCaseEnv with
    nodeOf := { node := fun p => (firstCaseNodeOf p).filter fun n => n.1 == 0 && n.2 <= last } }

private abbrev entryOnly := throughNode 0
private abbrev creation := throughNode 1

private def nextFrame (m : Machine SourcePt) : Bool :=
  match m.strand? [] with
  | none => false
  | some st =>
    match st.pending, st.mode, st.frames with
    | [], .run, f :: _ => m.ended.isNone && (entryOnly.nodeOf f.point).isNone
    | _, _, _ => false

example : ¬ RealizesProgram entryOnly.code entryOnly.env entryOnly.tc entryOnly.pr entryOnly.prog
    entryOnly.nodeOf entryOnly.val := by
  intro real
  have runs : (stepBy entryOnly.code entryOnly.env (Machine.start entryOnly.code) []).any nextFrame = true := by
    decide +kernel
  cases step : stepBy entryOnly.code entryOnly.env (Machine.start entryOnly.code) [] with
  | none => rw [step] at runs; cases runs
  | some m =>
    rw [step] at runs
    change nextFrame m = true at runs
    unfold nextFrame at runs
    split at runs
    · cases runs
    · rename_i st found
      split at runs
      · rename_i f rest pending mode stack
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at runs
        obtain ⟨live, missing⟩ := runs
        have running : RunningFrame entryOnly.code entryOnly.env m [] st f :=
          ⟨Reaches.tail (s := .strand []) (.refl _) step, live, found, pending, mode, rest, stack⟩
        obtain ⟨_, _, here, _⟩ := realizes_at real running
        rw [missing] at here
        cases here
      · cases runs

private theorem entryChecks (last : Nat) : (throughNode last).EntryChecks := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_,
    FirstCaseBody.main, rfl, by decide⟩
  · exact (show accepted firstCaseCells firstCaseNoFacts firstCaseBodies = true by decide +kernel)
  · exact (show programFormed firstCaseCells firstCaseNoFacts firstCaseBodies = true by decide +kernel)
  · exact (show namesFormed firstCaseBodies = true by decide +kernel)
  · change (some (0, 0) : Option (Nat × Nat)).filter (fun n => n.1 == 0 && n.2 <= last) = _
    simp
  · exact EntryRealized.empty (c := firstCaseCode) (prog := firstCaseBodies) (tc := firstCaseCells)
      (nodeOf := (throughNode last).nodeOf) rfl (fun _ => rfl) (by decide +kernel) (by decide +kernel)

example : entryOnly.AgreedRun (Machine.start entryOnly.code) := (entryChecks 0).initial

-- Even with no successor mapped, the initial handles have their creation types.
example : StrandCount.Count entryOnly (fun _ => 0) (Machine.start entryOnly.code)
    (some (HandleTypes.startCreations entryOnly)) :=
  CountSteps.initial (entryChecks 0) firstCaseCells_lawful fun _ eq => (Option.some.inj eq).symm

private def atStep : Nat → Machine SourcePt
  | 0 => Machine.start firstCaseCode
  | k + 1 => (stepBy firstCaseCode firstCaseEnv (atStep k) []).getD (atStep k)

private theorem rootStep (k : Nat) (ok : (stepBy firstCaseCode firstCaseEnv (atStep k) []).isSome = true) :
    stepAt firstCaseCode firstCaseEnv (atStep k) (.strand []) = some (atStep (k + 1)) := by
  change stepBy firstCaseCode firstCaseEnv (atStep k) [] = _
  rw [atStep]
  cases h : stepBy firstCaseCode firstCaseEnv (atStep k) [] with
  | none => rw [h] at ok; cases ok
  | some _ => rfl

private abbrev beforeCreation := atStep 0
private abbrev afterCreation := atStep 1

private def rowAtRoot (nodes : NodeMap SourcePt String) (m : Machine SourcePt) : Bool :=
  match m.strand? [] with
  | none => false
  | some st =>
    match st.pending, st.mode, st.frames with
    | [], .run, f :: _ =>
      frameRealizedB firstCaseCode firstCaseCells firstCaseBodies firstCaseNoFacts nodes firstCaseValues
        firstCaseIns m st f
    | _, _, _ => false

/-- A row runs at a mapped point and does not realize its node. -/
private def refusedRow (nodes : NodeMap SourcePt String) (m : Machine SourcePt) : Bool :=
  match m.strand? [] with
  | none => false
  | some st =>
    match st.pending, st.mode, st.frames with
    | [], .run, f :: _ =>
      m.ended.isNone && (nodes f.point).isSome &&
        !frameRealizedB firstCaseCode firstCaseCells firstCaseBodies firstCaseNoFacts nodes firstCaseValues
          firstCaseIns m st f
    | _, _, _ => false

-- The preheader itself is mapped. Restoring its successor makes its row realize again.
example : rowAtRoot creation.nodeOf beforeCreation = true ∧ refusedRow creation.nodeOf afterCreation = true ∧
    rowAtRoot (throughNode 2).nodeOf afterCreation = true := by
  decide +kernel

private abbrev entryFrame : Frame SourcePt := StartState.frame firstCaseCode
private abbrev entryStrand : Strand SourcePt := { id := [], frames := [entryFrame] }

private theorem runningAtStart {env : Env} {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt}
    (run : RunningFrame firstCaseCode env (Machine.start firstCaseCode) s st f) : st = entryStrand ∧ f = entryFrame := by
  obtain ⟨_, _, found, _, _, rest, frames⟩ := run
  have mem : st ∈ [entryStrand] := List.mem_of_find?_eq_some found
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨rfl, (List.cons.inj frames).1.symm⟩

private abbrev full := firstCaseRun firstCaseEnv

private theorem unfiltered {last : Nat} {p : SourcePt} {n : Nat × Nat} (h : (throughNode last).nodeOf p = some n) :
    firstCaseNodeOf p = some n := by
  change (firstCaseNodeOf p).filter (fun n => n.1 == 0 && n.2 <= last) = some n at h
  cases eq : firstCaseNodeOf p with
  | none => rw [eq] at h; cases h
  | some k =>
    rw [eq] at h
    unfold Option.filter at h
    dsimp only at h
    split at h
    · exact h
    · cases h

private theorem staticChecks (last : Nat) : (throughNode last).Static := by
  have h := firstCase_static
  unfold staticPremises at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, _⟩, h10⟩ := h
  exact ⟨entryChecks last, h3, h4, h5, h6, h7, h8, h10, firstCaseCells_lawful⟩

private theorem noAnswers (env : Env) (nodeOf : NodeMap SourcePt String) :
    FrameAnswersThroughout firstCaseCode env firstCaseCells firstCaseNoFacts nodeOf (fun _ _ => firstCaseValues) := by
  intro _ _ _ _ _ _ _ _ _ _ _ yes
  change false = true at yes
  cases yes

/-- With nodes 0 and 1 mapped the creation realizes node 0. -/
private theorem creationRow : creation.RealizesAt (Machine.start firstCaseCode) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s st f run
    obtain ⟨rfl, rfl⟩ := runningAtStart run
    have checked : frameRealizedB firstCaseCode firstCaseCells firstCaseBodies firstCaseNoFacts creation.nodeOf
        firstCaseValues firstCaseIns (Machine.start firstCaseCode) entryStrand entryFrame = true := by decide +kernel
    obtain ⟨fn, j, point, step, joins⟩ := frameRealizedB_spec firstCaseIns_eq checked
    refine ⟨fn, j, point, step, joins, fun _ _ yes => ?_⟩
    change false = true at yes
    cases yes
  · intro s st f store evs k w v d n run ok
    obtain ⟨fn, j, b, node, x, src, t, point, rest⟩ :=
      firstCase_creationsWalk firstCaseEnv _ s st f store evs k w v d n run ok
    refine ⟨fn, j, b, node, x, src, t, ?_, rest⟩
    obtain ⟨rfl, rfl⟩ := runningAtStart run
    have here : firstCaseNodeOf entryFrame.point = some (0, 0) := by decide +kernel
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (here.symm.trans point))
    exact (show creation.nodeOf entryFrame.point = some (0, 0) by decide +kernel)
  · intro s st f store evs ctl fn j b node run waits ok point body at_
    have all := (Realized.realizesAt_of (R := full) (m := Machine.start firstCaseCode)
      (firstCase_realizes firstCaseEnv) trivial).values
    exact all s st f store evs ctl fn j b node run waits ok (unfiltered point) body at_

/-- The facts of the shared objects there, judged by the same two nodes. -/
private theorem creationFacts : creation.SourceFacts (Machine.start firstCaseCode) := by
  have rows : frameFactsB firstCaseCode firstCaseCells firstCaseBodies firstCaseNoFacts creation.nodeOf
      firstCaseIns (Machine.start firstCaseCode) entryStrand entryFrame = true := by decide +kernel
  have guards : guardStateFit firstCaseCells firstCaseBodies creation.nodeOf (Machine.start firstCaseCode)
      entryStrand = true := by decide +kernel
  have closes : deliveredStateFit firstCaseCells firstCaseBodies creation.nodeOf (Machine.start firstCaseCode)
      entryStrand = true := by decide +kernel
  have quiet : beginCapture firstCaseCode (Machine.start firstCaseCode) entryStrand = none :=
    Option.isNone_iff_eq_none.mp (by decide +kernel)
  have only : ∀ st ∈ (Machine.start firstCaseCode : Machine SourcePt).strands, st = entryStrand :=
    fun _ mem => List.mem_singleton.mp mem
  refine ⟨⟨(statementObjectsLiveB_iff _).mp (by decide +kernel), ?_,
    ⟨⟨fun _ st mem => ?_, ?_, fun _ st mem => ?_⟩, fun _ st mem f after o capture => ?_⟩⟩,
    noAnswers _ _ _⟩
  · intro s st f fn j run point
    obtain ⟨rfl, rfl⟩ := runningAtStart run
    exact (frameFactsB_spec firstCaseIns_eq point rows).1
  · obtain rfl := only st mem
    exact guards
  · intro s st f fn j run point
    obtain ⟨rfl, rfl⟩ := runningAtStart run
    exact (frameFactsB_spec firstCaseIns_eq point rows).2
  · obtain rfl := only st mem
    exact closes
  · obtain rfl := only st mem
    cases quiet.symm.trans capture

private theorem carries (last : Nat) (m : Machine SourcePt) (src : StepSource) (n : Machine SourcePt) :
    (throughNode last).Carries m src n := by
  have kept : CapturesKept (throughNode last).code (throughNode last).env (throughNode last).tc (throughNode last).pr
      (throughNode last).prog (throughNode last).nodeOf (throughNode last).val := capturesKept_const firstCase_rebound
  exact kept m n src

private theorem startTaken : (Machine.start firstCaseCode : Machine SourcePt).taken = 0 := by decide +kernel

private theorem startOnly {u : Machine SourcePt}
    (path : UpTo creation.code creation.env (Machine.start firstCaseCode) u) : u = Machine.start firstCaseCode := by
  rcases path with before | ⟨_, eq⟩
  · exact (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq (CountedRuns.before_taken (R := creation) before) startTaken)).elim
  · exact eq

/-- The start is a source of the restricted map: its own row and facts are all
its history. -/
private theorem creationSource : creation.Reached (Machine.start firstCaseCode) := by
  refine Realized.ReachedWith.of_all
    ((staticChecks 1).realizes (fun u here => ?_) fun u src v _ => carries 1 u src v) (.refl _) firstCase_consts
    fun u first path => ?_
  · rw [startOnly here]
    exact creationRow
  · rw [startOnly (UpTo.of_path first path)]
    exact creationFacts

private theorem creationStep : stepAt creation.code creation.env (Machine.start firstCaseCode) (.strand []) =
    some afterCreation := rootStep 0 (by decide +kernel)

private theorem reachedCreation : Reaches creation.code creation.env (Machine.start creation.code) afterCreation :=
  Reaches.tail (.refl _) creationStep

/-- The root's creation is the one step from the start: no other strand and no
call of the host is there, and the inputs name no termination. -/
private theorem onlyCreation {src : StepSource} {n : Machine SourcePt}
    (step : stepAt firstCaseCode firstCaseEnv (Machine.start firstCaseCode) src = some n) : n = afterCreation := by
  cases src with
  | strand s =>
    have step' : stepBy firstCaseCode firstCaseEnv (Machine.start firstCaseCode) s = some n := step
    obtain ⟨st, mem, id⟩ := strand_of_stepBy step'
    have eq : st = entryStrand := List.mem_singleton.mp mem
    rw [eq] at id
    obtain rfl : ([] : StrandId) = s := id
    exact Option.some.inj (step.symm.trans creationStep)
  | host s =>
    have none_ : produceStep firstCaseEnv (Machine.start firstCaseCode : Machine SourcePt) s = none := by
      unfold produceStep
      split
      · rfl
      · rename_i st found
        have eq : st = entryStrand := List.mem_singleton.mp (List.mem_of_find?_eq_some found)
        subst eq
        rfl
    simp [stepAt, none_] at step
  | terminate =>
    have none_ : terminateStep firstCaseEnv (Machine.start firstCaseCode : Machine SourcePt) = none := rfl
    simp [stepAt, none_] at step

private theorem beforeOnly {u : Machine SourcePt} (before : StrictlyBefore creation.code creation.env afterCreation u) :
    u = Machine.start firstCaseCode := by
  have two : afterCreation.taken = 2 := by decide +kernel
  have few : u.taken < 2 := Nat.lt_of_lt_of_eq (CountedRuns.before_taken (R := creation) before) two
  rcases before.1.last with eq | ⟨w, src, first, last⟩
  · exact eq
  · have zero : w.taken < 1 := Nat.lt_of_lt_of_le (StrandSteps.taken_lt first last) (Nat.le_of_lt_succ few)
    have start_ : w = Machine.start firstCaseCode := by
      rcases first.last with eq | ⟨v, src', path, back⟩
      · exact eq
      · exact absurd (Nat.lt_of_lt_of_le (StrandSteps.taken_lt path back) (Nat.le_of_lt_succ zero)) (Nat.not_lt_zero _)
    rw [start_] at last
    rw [onlyCreation last, two] at few
    exact absurd few (Nat.lt_irrefl 2)

/-- The preheader is reached with one source before it, the creation. -/
private theorem creationArrived : creation.Arrived afterCreation :=
  .of_past (staticChecks 1) reachedCreation firstCase_consts
    (fun u before => by rw [beforeOnly before]; exact creationRow) fun u src v _ => carries 1 u src v

private theorem creationEdge : creation.Edge (Machine.start firstCaseCode) (.strand []) afterCreation :=
  ⟨carries 1 _ _ _, creationArrived,
    Realized.EntryNodes.of_bodies (R := creation) (by decide +kernel) _, (statementObjectsLiveB_iff _).mp (by decide +kernel)⟩

/-- The creation's own evidence gives agreement at the preheader and its
running frame, under a map that has no node for the preheader's successor. -/
private theorem creationAgrees : creation.AgreedRun afterCreation ∧
    ∀ s st f rest, RunningFrame creation.code creation.env afterCreation s st f → st.frames = f :: rest →
      creation.FrameAgreesAt afterCreation st.frames f [] [] := by
  have run := agreedRun_step returnAgrees creation _ _ _ creationSource creationEdge (entryChecks 1).initial creationStep
  exact ⟨run, fun _ _ _ _ running stack => (OpenStates.running_agrees run running stack).1⟩

private theorem frameRealizedB_of {nodes : NodeMap SourcePt String} {m : Machine SourcePt} {st : Strand SourcePt}
    {f : Frame SourcePt} {fn j : Nat} (point : nodes f.point = some (fn, j))
    (step : stepRealizes firstCaseCells firstCaseValues firstCaseBodies nodes firstCaseNoFacts fn j m.store f.act
      (rowStoreBefore firstCaseCode m st f) st.frames
      (execRow st.reach (Code.rowAt firstCaseCode f.point f.act) m.store []) = true)
    (joins : joinsTakeUnboundStarts m f
      (execRow st.reach (Code.rowAt firstCaseCode f.point f.act) m.store []) = true) :
    frameRealizedB firstCaseCode firstCaseCells firstCaseBodies firstCaseNoFacts nodes firstCaseValues
      firstCaseIns m st f = true := by
  unfold frameRealizedB
  rw [point]
  exact Bool.and_eq_true_iff.mpr ⟨by rw [nodeAtIns_eq firstCaseIns_eq fn j]; exact step, joins⟩

/-- The same preheader's row does not realize its node, so nothing above can
have used it. -/
example : ¬ creation.RealizesAt afterCreation := by
  intro real
  have fails : refusedRow creation.nodeOf afterCreation = true := by decide +kernel
  unfold refusedRow at fails
  split at fails
  · cases fails
  · rename_i st found
    split at fails
    · rename_i f rest pending mode stack
      simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at fails
      obtain ⟨⟨live, _⟩, no⟩ := fails
      have run : RunningFrame creation.code creation.env afterCreation [] st f :=
        ⟨reachedCreation, live, found, pending, mode, rest, stack⟩
      obtain ⟨_, _, point, step, joins, _⟩ := real.rows [] st f run
      exact Bool.false_ne_true (no.symm.trans (frameRealizedB_of point step joins))
    · cases fails

/-- What the count reads of a row at the entry: it keeps the handles, ends in
no exit, no start and nothing for the host, and hands handles on at the types
it found them at. -/
private def entryRowKept (row : RowResult SourcePt) : Bool :=
  match row with
  | .stuck _ => true
  | .ok store evs ctl =>
    decide ((storeHandles store ++ ctl.carriedHandles).Perm
      (storeHandles (Machine.start firstCaseCode : Machine SourcePt).store)) &&
    ctl.exitReleases.isNone &&
    (ctl.hostHandles creation.env entryFrame.origin
      ((Machine.start firstCaseCode : Machine SourcePt).counts entryFrame.origin) store).isEmpty &&
    (match ctl with | .start .. => false | _ => true) &&
    (match nodeAt? creation.tc creation.prog creation.pr 0 0 with
      | none => true
      | some (c, a, node) =>
        handleTypesKeptFrom (keyWidths (creation.val (Machine.start firstCaseCode) entryFrame)) c creation.prog
          (rowStoreBefore creation.code (Machine.start firstCaseCode) entryStrand entryFrame) (RowEvent.accesses evs)
          ctl 0 0 a node.evs)

private def entryReleasesNothing : Bool :=
  match creation.prog[0]? with
  | none => true
  | some b =>
    match b.nodes[0]?, creation.stateAt 0 0 with
    | some node, some a => (nodeReleases (ctxAt creation.tc (creation.pr 0) b 0) a node.evs).1.isEmpty
    | _, _ => true

private theorem entryKept {store : Store} {evs : List RowEvent} {ctl : Control SourcePt}
    (ok : creation.result (Machine.start firstCaseCode) entryStrand entryFrame = .ok store evs ctl) :
    entryRowKept (.ok store evs ctl) = true := by
  rw [← ok]
  decide +kernel

private theorem entryNode {fn j : Nat} (point : creation.nodeOf entryFrame.point = some (fn, j)) : fn = 0 ∧ j = 0 := by
  have here : creation.nodeOf entryFrame.point = some (0, 0) := by decide +kernel
  exact Prod.mk.inj (Option.some.inj (point.symm.trans here))

private theorem creationTypes : RowsKeepHandleTypesAt creation (Machine.start firstCaseCode) := by
  intro s st f fn j c a node store evs ctl run point at_ ok
  obtain ⟨rfl, rfl⟩ := runningAtStart run
  obtain ⟨rfl, rfl⟩ := entryNode point
  have kept := entryKept ok
  unfold entryRowKept at kept
  have types := (Bool.and_eq_true_iff.mp kept).2
  rw [at_] at types
  exact types

/-- The creation's row and history, all the count of the next machine reads. -/
private theorem creationEvidence : CountSteps.SourceEvidence creation (Machine.start firstCaseCode) := by
  refine ⟨creationSource, (entryChecks 1).initial, ?_, ?_, ?_, ?_⟩
  · intro s st f fn j store evs ctl run point ok
    obtain ⟨rfl, rfl⟩ := runningAtStart run
    obtain ⟨rfl, rfl⟩ := entryNode point
    have kept := entryKept ok
    simp only [entryRowKept, Bool.and_eq_true, decide_eq_true_eq] at kept
    refine ⟨kept.1.1.1.1, fun b node a body at_ state x t mem => ?_⟩
    have none_ : entryReleasesNothing = true := by decide +kernel
    unfold entryReleasesNothing at none_
    rw [body] at none_
    dsimp only at none_
    rw [at_, state] at none_
    rw [List.isEmpty_iff.mp none_] at mem
    cases mem
  · intro s st f fn j b node a store evs ctl rel run _ _ _ _ ok exits
    obtain ⟨rfl, rfl⟩ := runningAtStart run
    have kept := entryKept ok
    simp only [entryRowKept, Bool.and_eq_true] at kept
    rw [exits] at kept
    exact (Bool.false_ne_true kept.1.1.1.2).elim
  · intro s st f store evs ctl run ok
    obtain ⟨rfl, rfl⟩ := runningAtStart run
    have kept := entryKept ok
    simp only [entryRowKept, Bool.and_eq_true] at kept
    exact List.isEmpty_iff.mp kept.1.1.2
  · intro s st f store evs ctl run ok
    obtain ⟨rfl, rfl⟩ := runningAtStart run
    have kept := entryKept ok
    simp only [entryRowKept, Bool.and_eq_true] at kept
    cases ctl with
    | start => exact (Bool.false_ne_true kept.1.2).elim
    | _ => trivial

private theorem creationPast : CountSteps.EvidenceBefore creation afterCreation := fun u v src reach step rest => by
  rw [beforeOnly ⟨reach, v, src, step, rest⟩]
  exact creationEvidence

/-- The preheader's arrival has the frames and the count of the creation's one
step, although its own row does not realize its node. -/
private theorem creationCounted : creation.Arrival afterCreation :=
  Realized.Arrival.step (Realized.Arrival.initial (entryChecks 1) firstCaseCells_lawful) creationPast
    creationEdge.arrived creationEdge.captures creationEdge.entries creationStep

example : afterCreation.statementsLive ∧ HandlesCountedIn afterCreation := ⟨creationCounted.live, creationCounted.counted⟩

-- On every path of creations to it, the handle it holds is of the type the
-- object was created with.
example {H : List (ObjId × String)} (trail : HandleTypes.Trail creation afterCreation H) :
    StrandCount.Count creation (fun _ => 0) afterCreation (some H) :=
  CountSteps.trailed (show literalsWithoutHandles firstCaseBodies = true by decide +kernel) trail creationEdge.arrived
    creationPast (fun u v src reach step rest => by rw [beforeOnly ⟨reach, v, src, step, rest⟩]; exact creationTypes)
    (Option.isNone_iff_eq_none.mp (by decide +kernel))

private abbrev beforeStart := atStep 4
private abbrev beforeBegin := atStep 5

private theorem startStep : stepAt full.code full.env beforeStart (.strand []) = some beforeBegin :=
  rootStep 4 (by decide +kernel)

private theorem reachedStart : Reaches full.code full.env (Machine.start full.code) beforeStart := by
  have one : Reaches full.code full.env (Machine.start full.code) (atStep 1) :=
    Reaches.tail (s := .strand []) (.refl _) (rootStep 0 (by decide +kernel))
  have two : Reaches full.code full.env (Machine.start full.code) (atStep 2) :=
    one.tail (s := .strand []) (rootStep 1 (by decide +kernel))
  have three : Reaches full.code full.env (Machine.start full.code) (atStep 3) :=
    two.tail (s := .strand []) (rootStep 2 (by decide +kernel))
  exact three.tail (s := .strand []) (rootStep 3 (by decide +kernel))

private theorem reachedBegin : Reaches full.code full.env (Machine.start full.code) beforeBegin :=
  reachedStart.tail (s := .strand []) startStep

-- The step starts a child, and the parent then stands at a begin.
example : beforeStart.strands.length = 1 ∧ beforeBegin.strands.length = 2 ∧
    ((beforeBegin.strand? []).bind (beginCapture firstCaseCode beforeBegin)).isSome = true := by
  decide +kernel

private theorem fullParts : full.Static ∧ (∀ m, full.RealizesAt m) ∧ ∀ m src n, full.Carries m src n :=
  Realized.realization_iff.mp (firstCase_realizes firstCaseEnv)

private theorem fullSource {m : Machine SourcePt} (reach : Reaches full.code full.env (Machine.start full.code) m) :
    full.Reached m :=
  Realized.reached_of_premises (R := full) (firstCase_premises firstCaseEnv m reach)

private theorem beginArrived : full.Arrived beforeBegin :=
  .of_past fullParts.1 reachedBegin firstCase_consts (fun u _ => fullParts.2.1 u) fun u src v _ => fullParts.2.2 u src v

-- Neither the child's frame nor the parent's needs its own row, answers or
-- facts of shared objects to agree, even though the parent is at a begin.
private theorem startArrives : full.AgreedRun beforeBegin ∧
    ∀ s st f rest, RunningFrame full.code full.env beforeBegin s st f → st.frames = f :: rest →
      full.FrameAgreesAt beforeBegin st.frames f [] [] := by
  have source := fullSource reachedStart
  have run := agreedRun_step returnAgrees full _ _ _ source
    ⟨fullParts.2.2 _ _ _, beginArrived,
      Realized.EntryNodes.of_bodies (R := full) (by decide +kernel) _, (statementObjectsLiveB_iff _).mp (by decide +kernel)⟩
    (allAgree_of_agreeing returnAgrees full _ source) startStep
  exact ⟨run, fun _ _ _ _ running stack => (OpenStates.running_agrees run running stack).1⟩

-- Only the step from the begin takes where its strand names state, the fit of
-- what is open and the type the object was created with. With them and the
-- begin's row, the arrival is a source.
example (arrived : full.Arrived beforeBegin)
    (outside : OutsideState full.code full.env full.tc full.pr full.prog full.nodeOf beforeBegin)
    (contents : ContentsFit full.code full.env full.tc full.pr full.prog full.nodeOf beforeBegin)
    (row : full.RealizesAt beforeBegin) (answers : full.AnswersAt beforeBegin)
    (past : full.Before full.SourceFacts beforeBegin) :
    full.Reached beforeBegin ∧
      PassedFacts full.code full.env full.tc full.pr full.prog full.nodeOf beforeBegin := by
  have source := arrived.source row
    ⟨⟨(statementObjectsLiveB_iff _).mp (by decide +kernel), outside, contents⟩, answers⟩ past
  exact ⟨source, Realized.ReachedWith.passedFacts source⟩

example : full.Reached beforeBegin := by
  have source := fullSource reachedBegin
  exact beginArrived.source (fullParts.2.1 _) source.2.1 source.2.2.2.2.1

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m n : Machine P} {s : StrandId} {st : Strand P}
  {f : Frame P} {callers : List (Frame P)} {store : Store} {evs : List RowEvent} {entry next : P}
  {args : List (String × Held)}

-- A call's callee and a started strand's frame agree and share once the edge
-- has a first node to enter. Nothing is said of the row that node runs.
example {dests : List Place} (from_ : R.StepFrom m s st n) (pending : st.pending = []) (mode : st.mode = .run)
    (stack : st.frames = f :: callers) (row : R.result m st f = .ok store evs (.call entry args dests next)) :
    R.AllAgree n ∧ R.AllShare n :=
  ⟨callEntryAgrees C P Ty R m n s st f callers store evs entry args dests next from_ pending mode stack row,
    callEntryShares C P Ty R m n s st f callers store evs entry args dests next from_ pending mode stack row⟩

example {dest : Option Place} {walk : Option (Owned → List ObjId)} (from_ : R.StepFrom m s st n)
    (pending : st.pending = []) (mode : st.mode = .run) (stack : st.frames = f :: callers)
    (row : R.result m st f = .ok store evs (.start entry args dest next walk)) :
    R.AllAgree n ∧ R.AllShare n :=
  ⟨startStepAgrees C P Ty R m n s st f callers store evs entry args dest next walk from_ pending mode stack row,
    startStepShares C P Ty R m n s st f callers store evs entry args dest next walk from_ pending mode stack row⟩

-- A program realized throughout has the witness of each edge.
example (reached : R.Reached n) : R.EntryNodes n := reached.entryNodes

-- The count needed for ordering is available before the next row is read, and
-- reads no creation type and no literal.
example {u : Machine P} {src : StepSource} (keeps : RowsKeepHandlesAt R u) (exits : ExitsWalkTheirTypeAt R u)
    (bare : ∀ v, PassesThrough R.code R.env u v → HostValuesHoldNoHandleAt R v)
    (starts : ∀ v, PassesThrough R.code R.env u v → StartsWalkTheirTypeAt R v)
    (source : R.Reached u) (run : R.AgreedRun u) (old : CountSteps.Balance R u none)
    (step : stepAt R.code R.env u src = some m) : HandlesCountedIn m := by
  have result := CountSteps.advance_untyped keeps bare exits (StrandJoins.joins_before starts source)
    source run step old
  exact result.elim StrandCount.Count.counted fun done => done.2.1

-- Where the balance is no strong count, the host ended the execution: the
-- handles stay counted and the trace says so.
example (here : R.Arrival m) (ended : ¬ StrandCount.Count R (fun _ => 0) m none) :
    m.ended.isSome = true ∧ HandlesCountedIn m ∧ EndsByHost m.trace :=
  here.balance.resolve_left ended

-- Answers promised in order hold at a machine where no permission was taken,
-- the one about to take the first included, and at every one before it.
example (holds : ProvesHolds R.code R.env R.tc R.pr R.nodeOf R.val) (ordered : NoneTaken m) :
    R.AnswersAt m ∧ R.Before R.AnswersAt m :=
  ⟨holds m ordered, Realized.answersBefore holds ordered⟩

end

example {C P Ty : Type} [Code C P] [DecidableEq Ty] (R : Realized C P Ty)
    (real : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
    (holds : FrameAnswersThroughout R.code R.env R.tc R.pr R.nodeOf R.val)
    (constants : constantsHeld R.tc R.prog (Machine.start R.code).store = true)
    (keeps : RowsKeepHandles R) (bare : HostValuesHoldNoHandle R)
    (exits : ExitsWalkTheirType R) (starts : StartsWalkTheirType R)
    (waiting : ∃ waits, WaitsFormed waits R.prog) (contents : StateContentsFit R)
    (rows : RowsKeepHandleTypes R) (plain : literalsWithoutHandles R.prog = true) :
    StatementObjectsLive (P := P) R.code R.env ∧
      ∀ m, Reaches R.code R.env (Machine.start R.code) m → BeginsUnheld R m ∧ R.Reached m ∧ HandlesCountedIn m :=
  ⟨statementObjectsLive_of_realizes real holds constants keeps bare exits starts waiting contents rows plain,
    fun m reach =>
    have all := reached_of_realizes real holds constants keeps bare exits starts waiting contents rows plain m reach
    ⟨all.2.1, all.1, all.2.2.2⟩⟩

/-- Both functions of the first case wait. -/
theorem firstCase_waits : WaitsFormed (fun _ => true) firstCaseBodies := by
  decide +kernel

/-- No literal of the first case holds a handle. -/
theorem firstCase_literals : literalsWithoutHandles firstCaseBodies = true := by
  decide +kernel

/-- In the first case a strand that begins a statement holds nothing, at every
machine an execution reaches. -/
theorem firstCase_beginsUnheld (env : Env) (m : Machine SourcePt)
    (reach : Reaches firstCaseCode env (Machine.start firstCaseCode) m) : BeginsUnheld (firstCaseRun env) m :=
  beginsUnheld_of_waits ⟨_, firstCase_waits⟩
    (Realized.reached_of_premises (R := firstCaseRun env) (firstCase_premises env m reach))

example (env : Env) (keeps : RowsKeepHandles (firstCaseRun env))
    (bare : HostValuesHoldNoHandle (firstCaseRun env)) (exits : ExitsWalkTheirType (firstCaseRun env))
    (starts : StartsWalkTheirType (firstCaseRun env)) (rows : RowsKeepHandleTypes (firstCaseRun env)) (m : Machine SourcePt)
    (reach : Reaches firstCaseCode env (Machine.start firstCaseCode) m) :
    (firstCaseRun env).Reached m ∧ BeginsUnheld (firstCaseRun env) m ∧ (firstCaseRun env).AgreedRun m ∧
      HandlesCountedIn m :=
  reached_of_realizes (R := firstCaseRun env) (firstCase_realizes env) (noAnswers env _) firstCase_consts keeps bare exits starts
    ⟨_, firstCase_waits⟩
    (fun x hx => ((firstCase_premises env x hx).2.2.2.2.2.2 x hx (.refl _)).contents.toStatesFit)
    rows firstCase_literals m reach

end OwnFixture
