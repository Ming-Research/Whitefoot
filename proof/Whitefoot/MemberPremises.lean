module

public import Whitefoot.OwnStatements
public import Whitefoot.StatementFrames

/-!
# What a proof takes of a run whose members are not all calls

`RunPremises` compares each running frame's row with its node at the machine's
own store. Where a member that is not a call runs, a binding it declares is not
at the place its node names, so `RowsRealize` and each other clause that reads
the store in the activation of the statement (`Frame.readAct`) is false or
speaks of nothing. `MemberPremises` states the same clauses of a code with
members. Each reads the row and the store as `StatementFrames.lean` does.

- A clause that reads the store of one machine reads it with the source's
  names. That map of names is of the members running at that machine, so no
  clause compares two stores or two traces through it.
- The trace, the record, the races, the counts and the reachability of
  machines are of the machine itself.
- Where the machine goes from an iteration of a counted loop to the next, the
  source goes through the loop's header. A captured symbol may take a new value
  there for each reference the header rebinds (`passedHead`).

Where every member is a call, `MemberPremises` is `RunPremises`
(`memberPremises_iff`), and `MemberEdgeInputs` is `EdgeInputs`
(`memberEdgeInputs_iff`).
-/

@[expose] public section


namespace Kernel

variable {Ty : Type} [DecidableEq Ty]

/-- The references the header of a counted loop rebinds, where frame `g` is an
iteration of it and `g'` is another. -/
def passedHead (c : SiteCode) (nodes : NodeMap SourcePt Ty) (b : Body Ty) (g g' : Frame SourcePt) : List String :=
  if g.act != g'.act && MemberControl.sameLoop c g.point g'.point then
    ((((nodes.memberEnd g.point).bind fun p => b.nodes[p.2]?).bind (·.back)).map (reboundAt b)).getD []
  else []

omit [DecidableEq Ty] in
theorem passedHead_plain {c : SiteCode} {nodes : NodeMap SourcePt Ty} {b : Body Ty} {g g' : Frame SourcePt}
    (plain : g.point.inside = none) : passedHead c nodes b g g' = [] := by
  simp only [passedHead, MemberControl.sameLoop, plain, Bool.and_false, Bool.false_eq_true, ite_false]

namespace Realized

variable (R : Realized (Started SiteCode) SourcePt Ty)

/-! ## The clauses at one machine -/

/-- `RowsRealize`: a running frame's row realizes its node, or the frame is a
member at its end, which returns to the frame below (`OrderedReturn`). -/
def StatementRows (m : Machine SourcePt) : Prop :=
  ∀ (s : StrandId) (st : Strand SourcePt) (f : Frame SourcePt) (rest : List (Frame SourcePt)),
    RunningFrame R.code R.env m s st f → st.frames = f :: rest →
    (PointsStay (m.statementFrame f) (R.statementResult m st f) ∧ appliesNoWindow R.code f rest = true) ∧
    ((∃ fn j, R.nodeOf f.point = some (fn, j) ∧ StatementRealizes R m st f rest fn j ∧
      joinsTakeUnboundStarts m f (R.statementResult m st f) = true) ∨
    ∃ below tail, rest = below :: tail ∧ OrderedReturn R.prog R.nodeOf R.code m st f below)

/-- `AnswersGroundedAt`. -/
def StatementAnswersGrounded (m : Machine SourcePt) : Prop :=
  ∀ (s : StrandId) (st : Strand SourcePt) (f : Frame SourcePt) (fn j : Nat),
    OrderedFrame R.code R.env m s st f → R.nodeOf f.point = some (fn, j) →
    ∀ p q, R.pr fn j (.apart p q) = true → ∃ b, R.prog[fn]? = some b ∧
      apartGround R.tc (R.pr fn j) b (R.val m f) (R.statementStore m) (m.statementFrame f).readAct p q = true

/-- `RowsRealizeAt`. -/
def StatementRowsAt (m : Machine SourcePt) : Prop :=
  (NoneTaken m → R.StatementRows m) ∧ R.StatementAnswersGrounded m

/-- `CreationsWalkAt`. -/
def StatementCreationsWalk (m : Machine SourcePt) : Prop :=
  ∀ (s : StrandId) (st : Strand SourcePt) (f : Frame SourcePt) (store : Store) (evs : List RowEvent)
    (k : ObjKind) (w : Owned → List ObjId) (v : Owned) (d : Place) (n : SourcePt),
    OrderedFrame R.code R.env m s st f → R.statementResult m st f = .ok store evs (.create k w v d n) →
    ∃ t, R.nodeOf.creationType R.prog f.point k = some t ∧ w = releaseWalk R.tc t

/-- `HostValuesFitAt`. -/
def StatementHostValuesFit (m : Machine SourcePt) : Prop :=
  ∀ (s : StrandId) (st : Strand SourcePt) (f : Frame SourcePt) (store : Store) (evs : List RowEvent)
    (ctl : Control SourcePt) (fn j : Nat) (b : Body Ty) (node : Node Ty),
    OrderedFrame R.code R.env m s st f → st.completed = false →
    R.statementResult m st f = .ok store evs ctl →
    R.nodeOf f.point = some (fn, j) → R.prog[fn]? = some b → b.nodes[j]? = some node →
    controlValuesFit R.env { tc := R.tc, pr := R.pr fn, body := b, node := j, counted := countedAt b j }
      (R.val m f) R.prog node store m
      { m.statementFrame f with act := (m.statementFrame f).readAct } ctl = true

/-- `ProvesHoldsAt`. -/
def StatementAnswersHold (m : Machine SourcePt) : Prop :=
  ∀ (s : StrandId) (st : Strand SourcePt) (f : Frame SourcePt) (fn j : Nat),
    RunningFrame R.code R.env m s st f → R.nodeOf f.point = some (fn, j) →
    ∀ v, KeyVals (R.val m f) v → ∀ q, R.pr fn j q = true →
      q.answerHolds R.tc v (R.statementStore m) (m.statementFrame f).readAct = true

/-! ## The clause over one step -/

/-- `CapturesKeptOn`. The store read is that of the machine after the step
alone. -/
def StatementCapturesKept (m m' : Machine SourcePt) (src : StepSource) : Prop :=
  ∀ (t t' : StrandId) (st st' : Strand SourcePt) (g g' : Frame SourcePt),
    Reaches R.code R.env (Machine.start R.code) m → NoneTaken m' → src ≠ .terminate →
    stepAt R.code R.env m src = some m' →
    m.strand? t = some st → g ∈ speakers st.frames → m'.strand? t' = some st' → g'.readAct = g.readAct →
    (∀ rest, speakers st'.frames = g' :: rest →
      ∀ fn j b a, R.nodeOf.stateNode g'.point = some (fn, j) → R.prog[fn]? = some b →
      (analyzeBody R.tc (R.pr fn) b).pass.ins[j]? = some (some a) →
      CapturesCarried R.tc (reboundAt b j ++ passedHead R.code.code R.nodeOf b g g') a (R.val m g) (R.val m' g')
        (R.statementStore m') g'.readAct ∧
      HeaderLayouts R.tc (reboundAt b j ++ passedHead R.code.code R.nodeOf b g g') a (R.val m' g') (R.statementStore m')
        (stackRootTy R.prog R.nodeOf (readFrames R.nodeOf st'.frames) (R.statementStore m')) g'.readAct) ∧
    (∀ rest g0 rest', speakers st.frames = g :: rest → speakers st'.frames = g0 :: rest' → g' ∈ rest' →
      ∀ fn j b a, R.nodeOf.stateNode g'.point = some (fn, j) → R.prog[fn]? = some b →
      (analyzeBody R.tc (R.pr fn) b).pass.ins[j]? = some (some a) →
      CapturesCarried R.tc (reboundAt b j) a (R.val m g) (R.val m' g') (R.statementStore m') g'.readAct ∧
      HeaderLayouts R.tc (reboundAt b j) a (R.val m' g') (R.statementStore m')
        (stackRootTy R.prog R.nodeOf (readFrames R.nodeOf st'.frames) (R.statementStore m')) g'.readAct) ∧
    (∀ g0 rest g1 rest', speakers st.frames = g0 :: rest → g ∈ rest → speakers st'.frames = g1 :: rest' →
      g' ∈ rest' → R.val m' g' = R.val m g)

/-! ## The facts about shared objects -/

/-- A strand with its frames as the source has them. -/
def statementStrand (_ : Realized (Started SiteCode) SourcePt Ty) (m : Machine SourcePt) (st : Strand SourcePt) :
    Strand SourcePt := { st with frames := st.frames.map m.statementFrame }

/-- `MachineFacts`. -/
structure StatementFacts (m : Machine SourcePt) : Prop where
  statementsLive : m.statementsLive
  outsideState : ∀ (s : StrandId) (st : Strand SourcePt) (f : Frame SourcePt) (fn j : Nat),
    RunningFrame R.code R.env m s st f → R.nodeOf f.point = some (fn, j) →
    rowOutsideState (nodeAt? R.tc R.prog R.pr fn j) (nodeAt? R.tc R.prog R.pr) R.nodeOf (R.statementStore m)
      (m.statementFrame f).readAct (readFrames R.nodeOf st.frames) (R.statementResult m st f) = true
  guardFit : m.ended = none → ∀ st ∈ m.strands,
    guardStateFit R.tc R.prog R.nodeOf (R.statementMachine m) (R.statementStrand m st) = true
  openFit : ∀ (s : StrandId) (st : Strand SourcePt) (f : Frame SourcePt) (fn j : Nat),
    RunningFrame R.code R.env m s st f → R.nodeOf f.point = some (fn, j) →
    rowStateFit (nodeAt? R.tc R.prog R.pr fn j) (R.statementStore m) (m.statementFrame f).readAct
      (R.statementResult m st f) = true
  closeFit : m.ended = none → ∀ st ∈ m.strands,
    deliveredStateFit R.tc R.prog R.nodeOf.stateNode (R.statementMachine m) st = true
  beginType : m.ended = none → ∀ st ∈ m.strands, ∀ f after os,
    beginCapture R.code (R.statementMachine m) (R.statementStrand m st) = some (f, after, os) → ∀ o ∈ os,
      m.walks.any (·.1 == o) = true ∧
        ∀ t, CreatedAs R.code R.env R.prog R.nodeOf m o t →
          beginAtType R.tc R.prog R.nodeOf (readFrames R.nodeOf st.frames) { f with act := f.readAct } after o t = true
  words : WordsThere R.tc R.prog R.nodeOf (R.statementMachine m)
  namesAlike : ∀ (s : StrandId) (st : Strand SourcePt) (f : Frame SourcePt) (fn j : Nat),
    RunningFrame R.code R.env m s st f → R.nodeOf f.point = some (fn, j) →
    rowNamesAlike (nodeAt? R.tc R.prog R.pr fn j) (R.statementStore m) (m.statementFrame f).readAct
      (R.statementResult m st f) = true

/-! ## All of them -/

/-- `RunPremises` for a code with members. `checked` holds the clauses of
`RealizesOn` that speak of the program, its entry and its types: with no
machine and no step to speak of, it says nothing of a row. -/
structure MemberPremises (m : Machine SourcePt) : Prop where
  checked : RealizesOn (fun _ => False) (fun _ _ _ => False) R.code R.env R.tc R.pr R.prog R.nodeOf R.val
  rows : ∀ u, UpTo R.code R.env m u → R.StatementRowsAt u
  creations : ∀ u, UpTo R.code R.env m u → R.StatementCreationsWalk u
  hostValues : ∀ u, UpTo R.code R.env m u → R.StatementHostValuesFit u
  captures : ∀ u v src, Crossed R.code R.env m u src v → R.StatementCapturesKept u v src
  holds : ∀ u, UpTo R.code R.env m u → NoneTaken u → R.StatementAnswersHold u
  reaches : Reaches R.code R.env (Machine.start R.code) m
  ordered : NoneTaken m
  record : m.record = true
  clean : ¬ Race m.trace
  constants : constantsHeld R.tc R.prog (Machine.start R.code).store = true
  facts : ∀ u, Reaches R.code R.env (Machine.start R.code) u → Reaches R.code R.env u m → R.StatementFacts u

/-- `EdgeInputs` for a code with members. -/
def MemberEdgeInputs : Prop :=
  releaseInputsFormed R.prog = true ∧
  ∀ (m : Machine SourcePt) (st : Strand SourcePt) (f : Frame SourcePt) (fn j : Nat), R.MemberPremises m →
    (∃ s, RunningFrame R.code R.env m s st f) → R.nodeOf f.point = some (fn, j) →
    ∀ (b : Body Ty) (node : Node Ty), R.prog[fn]? = some b → b.nodes[j]? = some node →
    (∀ e ∈ node.evs, e.endsStep = true → ∃ scopes, e = .scopeExit scopes) →
    ∀ store evs ctl, R.statementResult m st f = .ok store evs ctl →
      edgeMovesFit R.tc b (m.statementFrame f).readAct st.reach (R.statementRow m f) (m.statementFrame f).point
        (R.statementStore m) node.evs (RowEvent.accesses evs) = true

/-! ## Where every member is a call -/

section
variable {R} {m : Machine SourcePt}

omit [DecidableEq Ty] in
theorem runningFrame_mem {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt}
    (run : RunningFrame R.code R.env m s st f) : st ∈ m.strands ∧ f ∈ st.frames := by
  obtain ⟨_, _, found, _, _, _, frames⟩ := run
  exact ⟨List.mem_of_find?_eq_some found, by rw [frames]; exact List.mem_cons_self⟩

omit [DecidableEq Ty] in
theorem statementStrand_plain (plain : ∀ u ∈ m.strands, ∀ g ∈ u.frames, g.point.inside = none)
    {st : Strand SourcePt} (strand : st ∈ m.strands) : R.statementStrand m st = st := by
  have same : st.frames.map m.statementFrame = st.frames :=
    (List.map_congr_left fun g mem => Machine.statementFrame_plain plain (plain st strand g mem)).trans (List.map_id _)
  unfold statementStrand
  exact congrArg (fun fs => ({ st with frames := fs } : Strand SourcePt)) same

/-- The frames of a strand that speak for an activation are among its own. -/
theorem speakers_mem {P : Type} [PointReading P] {fs : List (Frame P)} {g : Frame P} (mem : g ∈ speakers fs) : g ∈ fs := by
  induction fs with
  | nil => exact mem
  | cons f fs ih =>
    have step : speakers (f :: fs) = match speakers fs with
        | [] => [f]
        | h :: rest => if f.act != f.readAct && f.readAct == h.readAct then f :: rest else f :: h :: rest := rfl
    rw [step] at mem
    cases tail : speakers fs with
    | nil =>
      rw [tail] at mem
      rcases List.mem_singleton.mp mem with rfl
      exact List.mem_cons_self
    | cons h rest =>
      rw [tail] at mem ih
      simp only at mem
      split at mem
      · rcases List.mem_cons.mp mem with rfl | below
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih (List.mem_cons_of_mem _ below))
      · rcases List.mem_cons.mp mem with rfl | below
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih below)

theorem statementRows_iff (plain : m.CallMembersOnly R.code) :
    R.StatementRows m ↔ RowsRealize R.code R.env R.tc R.pr R.prog R.nodeOf R.val m := by
  unfold StatementRows RowsRealize
  refine forall_congr' fun s => forall_congr' fun st => forall_congr' fun f => forall_congr' fun rest => ?_
  refine forall_congr' fun run => forall_congr' fun frames => ?_
  have here := plain st (runningFrame_mem run).1 f (runningFrame_mem run).2
  rw [Machine.statementFrame_plain plain.inside here.1, statementResult_plain plain.inside here.1]
  refine and_congr Iff.rfl (or_congr ?_ ?_)
  · refine exists_congr fun fn => exists_congr fun j => and_congr Iff.rfl (and_congr ?_ Iff.rfl)
    exact statementRealizes_plain plain (runningFrame_mem run).1 (runningFrame_mem run).2
  · exact exists_congr fun below => exists_congr fun tail => and_congr Iff.rfl (orderedReturn_plain here.1)

theorem statementAnswersGrounded_iff (plain : m.CallMembersOnly R.code) :
    R.StatementAnswersGrounded m ↔ AnswersGroundedAt R.code R.env R.tc R.pr R.prog R.nodeOf R.val m := by
  unfold StatementAnswersGrounded AnswersGroundedAt
  refine forall_congr' fun s => forall_congr' fun st => forall_congr' fun f => forall_congr' fun fn =>
    forall_congr' fun j => forall_congr' fun run => ?_
  have here := plain st (runningFrame_mem run.1).1 f (runningFrame_mem run.1).2
  rw [Machine.statementFrame_plain plain.inside here.1, statementStore_plain plain.inside]

theorem statementRowsAt_iff (plain : m.CallMembersOnly R.code) :
    R.StatementRowsAt m ↔ RowsRealizeAt R.code R.env R.tc R.pr R.prog R.nodeOf R.val m :=
  and_congr (forall_congr' fun _ => statementRows_iff plain) (statementAnswersGrounded_iff plain)

omit [DecidableEq Ty] in
theorem statementCreationsWalk_iff (plain : m.CallMembersOnly R.code) :
    R.StatementCreationsWalk m ↔ CreationsWalkAt R.code R.env R.tc R.prog R.nodeOf m := by
  unfold StatementCreationsWalk CreationsWalkAt
  refine forall_congr' fun s => forall_congr' fun st => forall_congr' fun f => forall_congr' fun store =>
    forall_congr' fun evs => forall_congr' fun k => forall_congr' fun w => forall_congr' fun v =>
    forall_congr' fun d => forall_congr' fun n => forall_congr' fun run => ?_
  have here := plain st (runningFrame_mem run.1).1 f (runningFrame_mem run.1).2
  rw [statementResult_plain plain.inside here.1]

omit [DecidableEq Ty] in
theorem statementHostValuesFit_iff (plain : m.CallMembersOnly R.code) :
    R.StatementHostValuesFit m ↔ HostValuesFitAt R.code R.env R.tc R.pr R.prog R.nodeOf R.val m := by
  unfold StatementHostValuesFit HostValuesFitAt
  refine forall_congr' fun s => forall_congr' fun st => forall_congr' fun f => forall_congr' fun store =>
    forall_congr' fun evs => forall_congr' fun ctl => forall_congr' fun fn => forall_congr' fun j =>
    forall_congr' fun b => forall_congr' fun node => forall_congr' fun run => ?_
  have here := plain st (runningFrame_mem run.1).1 f (runningFrame_mem run.1).2
  rw [Machine.statementFrame_plain plain.inside here.1, statementResult_plain plain.inside here.1]

omit [DecidableEq Ty] in
theorem statementAnswersHold_iff (plain : m.CallMembersOnly R.code) :
    R.StatementAnswersHold m ↔ ProvesHoldsAt R.code R.env R.tc R.pr R.nodeOf R.val m := by
  unfold StatementAnswersHold ProvesHoldsAt
  refine forall_congr' fun s => forall_congr' fun st => forall_congr' fun f => forall_congr' fun fn =>
    forall_congr' fun j => forall_congr' fun run => ?_
  have here := plain st (runningFrame_mem run).1 f (runningFrame_mem run).2
  rw [Machine.statementFrame_plain plain.inside here.1, statementStore_plain plain.inside]

theorem statementCapturesKept_iff {m' : Machine SourcePt} {src : StepSource} (plain : m.CallMembersOnly R.code)
    (after : m'.CallMembersOnly R.code) :
    R.StatementCapturesKept m m' src ↔ CapturesKeptOn R.code R.env R.tc R.pr R.prog R.nodeOf R.val m m' src := by
  unfold StatementCapturesKept CapturesKeptOn
  refine forall_congr' fun t => forall_congr' fun t' => forall_congr' fun st => forall_congr' fun st' =>
    forall_congr' fun g => forall_congr' fun g' => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun found => forall_congr' fun mem => ?_
  have here := plain.inside st (List.mem_of_find?_eq_some found) g (speakers_mem mem)
  simp only [passedHead_plain here, List.append_nil, statementStore_plain after.inside]

theorem statementFacts_iff (plain : m.CallMembersOnly R.code) :
    R.StatementFacts m ↔ MachineFacts R.code R.env R.tc R.pr R.prog R.nodeOf m := by
  have store : R.statementStore m = m.store := statementStore_plain plain.inside
  have machine : R.statementMachine m = m := statementMachine_plain plain.inside
  have view : ∀ {s st f}, RunningFrame R.code R.env m s st f → m.statementFrame f = f ∧
      R.statementResult m st f = execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] := by
    intro s st f run
    have here := (plain st (runningFrame_mem run).1 f (runningFrame_mem run).2).1
    exact ⟨Machine.statementFrame_plain plain.inside here, statementResult_plain plain.inside here⟩
  constructor
  · intro h
    refine ⟨h.statementsLive, ?_, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
    · intro s st f fn j run point
      have fact := h.outsideState s st f fn j run point
      rw [(view run).1, (view run).2, store] at fact
      exact fact
    · intro live st mem
      have fact := h.guardFit live st mem
      rw [machine, statementStrand_plain plain.inside mem] at fact
      exact fact
    · intro s st f fn j run point
      have fact := h.openFit s st f fn j run point
      rw [(view run).1, (view run).2, store] at fact
      exact fact
    · intro live st mem
      have fact := h.closeFit live st mem
      rw [machine] at fact
      exact fact
    · intro live st mem f after os begun
      refine h.beginType live st mem f after os ?_
      rw [machine, statementStrand_plain plain.inside mem]
      exact begun
    · have fact := h.words
      rw [machine] at fact
      exact fact
    · intro s st f fn j run point
      have fact := h.namesAlike s st f fn j run point
      rw [(view run).1, (view run).2, store] at fact
      exact fact
  · intro h
    refine ⟨h.statementsLive, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro s st f fn j run point
      rw [(view run).1, (view run).2, store]
      exact h.outsideState s st f fn j run point
    · intro live st mem
      rw [machine, statementStrand_plain plain.inside mem]
      exact h.contents.guardFit live st mem
    · intro s st f fn j run point
      rw [(view run).1, (view run).2, store]
      exact h.contents.openFit s st f fn j run point
    · intro live st mem
      rw [machine]
      exact h.contents.closeFit live st mem
    · intro live st mem f after os begun
      rw [machine, statementStrand_plain plain.inside mem] at begun
      exact h.contents.beginType live st mem f after os begun
    · rw [machine]
      exact h.words
    · intro s st f fn j run point
      rw [(view run).1, (view run).2, store]
      exact h.namesAlike s st f fn j run point

/-- Where every machine on the way to `m` has call members alone, the premises
for a code with members are `RunPremises`. -/
theorem memberPremises_iff (plain : ∀ u, UpTo R.code R.env m u → u.CallMembersOnly R.code) :
    R.MemberPremises m ↔ R.premises m := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, _, _, _, cells⟩ := h.checked
    refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ?_, ⟨?_, ?_⟩, ?_, cells⟩, ?_, ⟨h.reaches, h.ordered⟩,
      h.record, h.clean, h.constants, ?_⟩
    · exact fun u on => (statementRowsAt_iff (plain u on)).mp (h.rows u on)
    · exact fun u on => (statementCreationsWalk_iff (plain u on)).mp (h.creations u on)
    · exact fun u on => (statementHostValuesFit_iff (plain u on)).mp (h.hostValues u on)
    · intro u v src over
      exact (statementCapturesKept_iff (plain u (UpTo.of_path over.1 (Reaches.step _ _ _ _ over.2.1 over.2.2)))
        (plain v (UpTo.of_path (Reaches.tail over.1 over.2.1) over.2.2))).mp (h.captures u v src over)
    · exact fun u on free => (statementAnswersHold_iff (plain u on)).mp (h.holds u on free)
    · exact fun u reach path => (statementFacts_iff (plain u (UpTo.of_path reach path))).mp (h.facts u reach path)
  · rintro ⟨real, holds, ⟨reaches, ordered⟩, record, clean, constants, facts⟩
    have checked := real.mono (on' := fun _ => False) (over' := fun _ _ _ => False) (fun _ h => h.elim)
      (fun _ _ _ h => h.elim)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rows, ⟨walks, values⟩, edges, _⟩ := real
    refine ⟨checked, ?_, ?_, ?_, ?_, ?_, reaches, ordered, record, clean, constants, ?_⟩
    · exact fun u on => (statementRowsAt_iff (plain u on)).mpr (rows u on)
    · exact fun u on => (statementCreationsWalk_iff (plain u on)).mpr (walks u on)
    · exact fun u on => (statementHostValuesFit_iff (plain u on)).mpr (values u on)
    · intro u v src over
      exact (statementCapturesKept_iff (plain u (UpTo.of_path over.1 (Reaches.step _ _ _ _ over.2.1 over.2.2)))
        (plain v (UpTo.of_path (Reaches.tail over.1 over.2.1) over.2.2))).mpr (edges u v src over)
    · exact fun u on free => (statementAnswersHold_iff (plain u on)).mpr (holds u on free)
    · exact fun u reach path => (statementFacts_iff (plain u (UpTo.of_path reach path))).mpr (facts u reach path)

/-- In a code whose executions have call members alone, the inputs of the
edges are `EdgeInputs`. -/
theorem memberEdgeInputs_iff
    (plain : ∀ u, Reaches R.code R.env (Machine.start R.code) u → u.CallMembersOnly R.code) :
    R.MemberEdgeInputs ↔ EdgeInputs R := by
  have same : ∀ {m}, Reaches R.code R.env (Machine.start R.code) m → (R.MemberPremises m ↔ R.premises m) :=
    fun {m} reach => memberPremises_iff fun u on => plain u (by
      rcases on with before | ⟨_, rfl⟩
      · exact before.1
      · exact reach)
  constructor
  · rintro ⟨formed, moves⟩
    refine ⟨formed, fun m st f fn j run b node body found only store evs ctl ran => ?_⟩
    obtain ⟨premises, ⟨s, running⟩, point⟩ := run
    have calls := plain m running.1
    have here := (calls st (runningFrame_mem running).1 f (runningFrame_mem running).2).1
    have fact := moves m st f fn j ((same running.1).mpr premises) ⟨s, running⟩ point b node body found only store evs ctl
      ((statementResult_plain calls.inside here).trans ran)
    rw [Machine.statementFrame_plain calls.inside here, statementRow_plain calls.inside here,
      statementStore_plain calls.inside] at fact
    exact fact
  · rintro ⟨formed, moves⟩
    refine ⟨formed, fun m st f fn j premises running point b node body found only store evs ctl ran => ?_⟩
    obtain ⟨s, running⟩ := running
    have calls := plain m running.1
    have here := (calls st (runningFrame_mem running).1 f (runningFrame_mem running).2).1
    rw [Machine.statementFrame_plain calls.inside here, statementRow_plain calls.inside here,
      statementStore_plain calls.inside]
    exact moves m st f fn j ⟨(same running.1).mp premises, ⟨s, running⟩, point⟩ b node body found only store evs ctl
      ((statementResult_plain calls.inside here).symm.trans ran)

end

end Realized

end Kernel
