import Whitefoot.OwnProofs.RunStops
import Whitefoot.OwnProofs.MemberReading

/-!
# Chapter 7's relation with a member read as a statement

The premises of chapter 7 about a run, asked at the machines whose execution
has taken no site and with each frame read in the activation that reached its
group: a definition names a binding in `Frame.readAct`, and reads a strand's
frames as `readFrames` gives them.
-/

namespace Kernel.Reading

section
variable {C P Ty : Type} [Code C P]

/-- A frame runs a row in an execution that has taken no site. -/
def OrderedFrame (c : C) (env : Env) (m : Machine P) (s : StrandId) (st : Strand P) (f : Frame P) : Prop :=
  RunningFrame c env m s st f ∧ NoneTaken m

/-- `Reaches` of such an execution. -/
def OrderedAt (c : C) (env : Env) (m : Machine P) : Prop :=
  Reaches c env (Machine.start c) m ∧ NoneTaken m

/-- `Kernel.CreationsWalkTheirType` where no site was taken. -/
def CreationsWalkTheirType (c : C) (env : Env) (tc : TypeCells Ty) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty) :
    Prop :=
  ∀ (m : Machine P) (s : StrandId) (st : Strand P) (f : Frame P) (store : Store) (evs : List RowEvent)
    (k : ObjKind) (w : Owned → List ObjId) (v : Owned) (d : Place) (n : P),
    OrderedFrame c env m s st f →
    execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs (.create k w v d n) →
    ∃ (fn j : Nat) (b : Body Ty) (node : Node Ty) (x : String) (src : Src Ty) (t : Ty),
      nodeOf f.point = some (fn, j) ∧ prog[fn]? = some b ∧ b.nodes[j]? = some node ∧
      node.evs.getLast? = some (.share x src t) ∧ w = releaseWalk tc t

/-- What a row makes of its control, as the frame of the activation it is read
in sees it (`MemberControl.read`). A row without a result has none. -/
def seenResult [PointReading P] (b : Body Ty) (fn : Nat) (nodeOf : NodeMap P Ty) (f : Frame P)
    (rest : List (Frame P)) (started : Nat) (node : Node Ty) : RowResult P → Option (RowResult P)
  | .ok store evs ctl => (MemberControl.read b fn nodeOf f rest started node ctl).map (.ok store evs)
  | .stuck why => some (.stuck why)

variable [DecidableEq Ty] [PointReading P]

/-- `Kernel.HostValuesFit` where no site was taken. -/
def HostValuesFit (c : C) (env : Env) (tc : TypeCells Ty)
    (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (val : Machine P → Frame P → Valuation) : Prop :=
  ∀ (m : Machine P) (s : StrandId) (st : Strand P) (f : Frame P) (store : Store) (evs : List RowEvent)
    (ctl : Control P) (fn j : Nat) (b : Body Ty) (node : Node Ty),
    OrderedFrame c env m s st f → st.completed = false →
    execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs ctl →
    nodeOf f.point = some (fn, j) → prog[fn]? = some b → b.nodes[j]? = some node →
    controlValuesFit env { tc, pr := pr fn, body := b, node := j, counted := countedAt b j }
      (val m f) prog node store m { f with act := f.readAct } ctl = true

/-- `Kernel.CapturesKept` for the frames that speak for the activations of a
strand (`speakers`): the frame of the same activation in the machine the step
starts from is the one that spoke for it there, a member or the starter. -/
def CapturesKept (c : C) (env : Env) (tc : TypeCells Ty)
    (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (val : Machine P → Frame P → Valuation) : Prop :=
  ∀ (m m' : Machine P) (src : StepSource) (t t' : StrandId) (st st' : Strand P) (g g' : Frame P),
    Reaches c env (Machine.start c) m → NoneTaken m' → src ≠ .terminate → stepAt c env m src = some m' →
    m.strand? t = some st → g ∈ speakers st.frames → m'.strand? t' = some st' → g'.readAct = g.readAct →
    (∀ rest, speakers st'.frames = g' :: rest →
      ∀ fn j b a, nodeOf.stateNode g'.point = some (fn, j) → prog[fn]? = some b →
      (analyzeBody tc (pr fn) b).pass.ins[j]? = some (some a) →
      CapturesCarried tc (reboundAt b j) a (val m g) (val m' g') m'.store g'.readAct ∧
      HeaderLayouts tc (reboundAt b j) a (val m' g') m'.store
        (stackRootTy prog nodeOf (readFrames nodeOf st'.frames) m'.store) g'.readAct) ∧
    (∀ rest g0 rest', speakers st.frames = g :: rest → speakers st'.frames = g0 :: rest' → g' ∈ rest' →
      ∀ fn j b a, nodeOf.stateNode g'.point = some (fn, j) → prog[fn]? = some b →
      (analyzeBody tc (pr fn) b).pass.ins[j]? = some (some a) →
      CapturesCarried tc (reboundAt b j) a (val m g) (val m' g') m'.store g'.readAct ∧
      HeaderLayouts tc (reboundAt b j) a (val m' g') m'.store
        (stackRootTy prog nodeOf (readFrames nodeOf st'.frames) m'.store) g'.readAct) ∧
    (∀ g0 rest g1 rest', speakers st.frames = g0 :: rest → g ∈ rest → speakers st'.frames = g1 :: rest' →
      g' ∈ rest' → val m' g' = val m g)

/-- `Kernel.StatesFit` where the frames are read so. -/
structure StatesFit (c : C) (env : Env) (tc : TypeCells Ty)
    (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (m : Machine P) : Prop where
  /-- A guard about to be tested reads a whole state of its statement's type
  (`guardStateFit`). -/
  guardFit : m.ended = none → ∀ st ∈ m.strands, guardStateFit tc prog nodeOf m st = true
  /-- A row leaves the state its frame's statement has open whole, but for the
  pending result of a consuming update (`openStateFit`). -/
  openFit : ∀ (s : StrandId) (st : Strand P) (f : Frame P) (fn j : Nat), RunningFrame c env m s st f →
    nodeOf f.point = some (fn, j) →
    rowStateFit (nodeAt? tc prog pr fn j) m.store f.readAct
      (execRow st.reach (Code.rowAt c f.point f.act) m.store []) = true
  /-- The state a close receives is of the type its result is an option of
  (`deliveredStateFit`). -/
  closeFit : m.ended = none → ∀ st ∈ m.strands, deliveredStateFit tc prog nodeOf.stateNode m st = true

/-- `Kernel.ContentsFit` where the frames are read so. -/
structure ContentsFit (c : C) (env : Env) (tc : TypeCells Ty)
    (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (m : Machine P) : Prop extends Reading.StatesFit c env tc pr prog nodeOf m where
  /-- A begin names objects some creation made, each at every type a creation
  on a path to `m` made it with (`beginAtType`). Key membership is required
  even before recovering a creation from realization. -/
  beginType : m.ended = none → ∀ st ∈ m.strands, ∀ f after os, beginCapture c m st = some (f, after, os) → ∀ o ∈ os,
    m.walks.any (·.1 == o) = true ∧
      ∀ t, CreatedAs c env prog nodeOf m o t →
        beginAtType tc prog nodeOf (readFrames nodeOf st.frames) { f with act := f.readAct } after o t = true

/-- `Kernel.OutsideState` where the frames are read so. -/
def OutsideState (c : C) (env : Env) (tc : TypeCells Ty)
    (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (m : Machine P) : Prop :=
  ∀ (s : StrandId) (st : Strand P) (f : Frame P) (fn j : Nat), RunningFrame c env m s st f →
    nodeOf f.point = some (fn, j) →
    rowOutsideState (nodeAt? tc prog pr fn j) (nodeAt? tc prog pr) nodeOf m.store f.readAct
      (readFrames nodeOf st.frames) (execRow st.reach (Code.rowAt c f.point f.act) m.store []) = true

/-- `Kernel.MachineFacts` where the frames are read so. -/
structure MachineFacts (c : C) (env : Env) (tc : TypeCells Ty)
    (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (m : Machine P) : Prop where
  /-- The objects atomic statements hold or have begun on live. -/
  statementsLive : m.statementsLive
  /-- The strand of a begin names no state, and a frame passed a state reaches
  it through no statement of its own. -/
  outsideState : Reading.OutsideState c env tc pr prog nodeOf m
  /-- The states of the objects fit their creation types. -/
  contents : Reading.ContentsFit c env tc pr prog nodeOf m
  /-- The statement bindings of a running frame that name one object are
  declared alike (`rowNamesAlike`). -/
  namesAlike : ∀ (s : StrandId) (st : Strand P) (f : Frame P) (fn j : Nat), RunningFrame c env m s st f →
    nodeOf f.point = some (fn, j) →
    rowNamesAlike (nodeAt? tc prog pr fn j) m.store f.readAct
      (execRow st.reach (Code.rowAt c f.point f.act) m.store []) = true

/-- `Kernel.PassedFacts` where the frames are read so. -/
def PassedFacts (c : C) (env : Env) (tc : TypeCells Ty)
    (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (m : Machine P) : Prop :=
  ∀ m₀ : Machine P, Reaches c env (Machine.start c) m₀ → Reaches c env m₀ m →
    Reading.MachineFacts c env tc pr prog nodeOf m₀

/-- Whether a step of running frame `f`, above the frames `rest` of its strand,
realizes node `j` of function `fn`: `stepRealizesAt` in the activation the
frame is read in, of the control that activation sees. -/
def frameRealizes (tc : TypeCells Ty) (val : Valuation) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (pr : Nat → Nat → Query Ty → Bool) (fn j : Nat) (st : Store) (before : Nat → Option Store) (f : Frame P)
    (rest : List (Frame P)) (started : Nat) (res : RowResult P) : Bool :=
  (nodeAt? tc prog pr fn j).any fun at_ =>
    (seenResult at_.1.body fn nodeOf f rest started at_.2.2 res).any fun seen =>
      stepRealizesAt (some at_) val prog nodeOf fn st f.readAct before (readFrames nodeOf (f :: rest)) seen

/-- The points a row of frame `f` goes on at read the activation the frame
does, and a function's entry reads its own. -/
def PointsStay (f : Frame P) : RowResult P → Prop
  | .ok _ _ ctl => InOrder.EntryReadsOwn ctl ∧
      (f.readAct = f.act → ∀ p ∈ ctl.continuations, ({ f with point := p } : Frame P).readAct = f.act)
  | .stuck _ => True

/-- The rows a machine's running frames run realize the program. A running
frame is at a node, or it is a member at its end, which returns with nothing to
do. -/
def RowsRealize (c : C) (env : Env) (tc : TypeCells Ty)
    (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (val : Machine P → Frame P → Valuation) (m : Machine P) : Prop :=
  ∀ (s : StrandId) (st : Strand P) (f : Frame P) (rest : List (Frame P)),
    RunningFrame c env m s st f → st.frames = f :: rest →
    PointsStay f (execRow st.reach (Code.rowAt c f.point f.act) m.store []) ∧
    ((∃ fn j, nodeOf f.point = some (fn, j) ∧
      frameRealizes tc (val m f) prog nodeOf pr fn j m.store (rowStoreBefore c m st f) f rest
        (m.counts f.origin).started (execRow st.reach (Code.rowAt c f.point f.act) m.store []) = true ∧
      joinsTakeUnboundStarts m f (execRow st.reach (Code.rowAt c f.point f.act) m.store []) = true ∧
      ∀ p q, pr fn j (.apart p q) = true → ∃ b, prog[fn]? = some b ∧
        apartGround tc (pr fn j) b (val m f) m.store f.readAct p q = true) ∨
    ∃ below tail, rest = below :: tail ∧
      MemberControl.ends nodeOf f below (Code.rowAt c f.point f.act) = true)

/-- `Kernel.RealizesProgram` where a member is read as a statement of the
activation that reached its group. -/
def RealizesProgram (c : C) (env : Env) (tc : TypeCells Ty)
    (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (val : Machine P → Frame P → Valuation) : Prop :=
  accepted tc pr prog = true ∧ programFormed tc pr prog = true ∧ programArgsApart tc pr prog = true ∧
  callsTyped tc prog = true ∧ tailArgsFromParams tc pr prog = true ∧
  rowsCover tc pr prog = true ∧ writesFromRows prog = true ∧ refArgsApart tc pr prog = true ∧
  namesFormed prog = true ∧
  (nodeOf (Code.entry c) = some (0, 0) ∧ ∀ a, PointReading.act (Code.entry (P := P) c) a = a) ∧
  (EntryRealized c tc prog nodeOf ∧ entryReturnsOne prog = true) ∧
  (∀ m, NoneTaken m → RowsRealize c env tc pr prog nodeOf val m) ∧
  (Reading.CreationsWalkTheirType c env tc prog nodeOf ∧ Reading.HostValuesFit c env tc pr prog nodeOf val) ∧
    Reading.CapturesKept c env tc pr prog nodeOf val ∧ LawfulCells tc

omit [DecidableEq Ty] in
/-- `Kernel.ProvesHoldsAt` in the activation the frame is read in. -/
def ProvesHoldsAt (c : C) (env : Env) (tc : TypeCells Ty)
    (pr : Nat → Nat → Query Ty → Bool) (nodeOf : NodeMap P Ty)
    (val : Machine P → Frame P → Valuation) (m : Machine P) : Prop :=
  ∀ (s : StrandId) (st : Strand P) (f : Frame P) (fn j : Nat),
    RunningFrame c env m s st f → nodeOf f.point = some (fn, j) →
    ∀ v, KeyVals (val m f) v → ∀ q, pr fn j q = true → q.answerHolds tc v m.store f.readAct = true

omit [DecidableEq Ty] in
/-- `Kernel.ProvesHolds` in the activation the frame is read in. -/
def ProvesHolds (c : C) (env : Env) (tc : TypeCells Ty)
    (pr : Nat → Nat → Query Ty → Bool) (nodeOf : NodeMap P Ty)
    (val : Machine P → Frame P → Valuation) : Prop :=
  ∀ m, NoneTaken m → Reading.ProvesHoldsAt c env tc pr nodeOf val m

/-- `Kernel.RunPremises` at a machine whose execution has taken no site. -/
def RunPremises (c : C) (env : Env) (tc : TypeCells Ty)
    (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (val : Machine P → Frame P → Valuation) (m : Machine P) : Prop :=
  Reading.RealizesProgram c env tc pr prog nodeOf val ∧ Reading.ProvesHolds c env tc pr nodeOf val ∧
    (Reaches c env (Machine.start c) m ∧ NoneTaken m) ∧ m.record = true ∧ ¬ Race m.trace ∧
    constantsHeld tc prog (Machine.start c).store = true ∧ Reading.PassedFacts c env tc pr prog nodeOf m

end

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty] [PointReading P]

/-- `Realized.runs` of a frame read so. -/
def Runs (R : Realized C P Ty) (m : Machine P) (st : Strand P) (f : Frame P) (fn j : Nat) : Prop :=
  Reading.RunPremises R.code R.env R.tc R.pr R.prog R.nodeOf R.val m ∧ (∃ s, RunningFrame R.code R.env m s st f) ∧
    R.nodeOf f.point = some (fn, j)

/-- `Kernel.EdgeInputs` of frames read so. -/
def EdgeInputs (R : Realized C P Ty) : Prop :=
  releaseInputsFormed R.prog = true ∧
  ∀ (m : Machine P) (st : Strand P) (f : Frame P) (fn j : Nat), Runs R m st f fn j →
    ∀ (b : Body Ty) (node : Node Ty), R.prog[fn]? = some b → b.nodes[j]? = some node →
    (∀ e ∈ node.evs, e.endsStep = true → ∃ scopes, e = .scopeExit scopes) →
    ∀ store evs ctl, R.result m st f = .ok store evs ctl →
      edgeMovesFit R.tc b f.readAct st.reach (Code.rowAt R.code f.point f.act) f.point m.store
        node.evs (RowEvent.accesses evs) = true

/-- `Kernel.RowsKeepHandles` of frames read so. -/
def RowsKeepHandles (R : Realized C P Ty) : Prop :=
  ∀ (m : Machine P) (s : StrandId) (st : Strand P) (f : Frame P) (fn j : Nat) (store : Store)
    (evs : List RowEvent) (ctl : Control P),
    OrderedFrame R.code R.env m s st f → R.nodeOf f.point = some (fn, j) →
    R.result m st f = .ok store evs ctl →
    (storeHandles store ++ ctl.carriedHandles).Perm (storeHandles m.store) ∧
    ∀ (b : Body Ty) (node : Node Ty) (a : AState Ty), R.prog[fn]? = some b → b.nodes[j]? = some node →
      R.stateAt fn j = some a →
      ∀ (x : String) (t : Ty), ((bindingLoc x : Loc Ty), t) ∈ (nodeReleases (ctxAt R.tc (R.pr fn) b j) a node.evs).1 →
        b.decl? x = none → ∀ v, store.root? (.binding f.readAct x) = some (.owned v) → fitsTy R.tc t v = true

/-- `Kernel.HostValuesHoldNoHandle` where no site was taken. -/
def HostValuesHoldNoHandle (R : Realized C P Ty) : Prop :=
  ∀ (m : Machine P) (s : StrandId) (st : Strand P) (f : Frame P) (store : Store) (evs : List RowEvent)
    (ctl : Control P), OrderedFrame R.code R.env m s st f → R.result m st f = .ok store evs ctl →
    ctl.hostHandles R.env f.origin (m.counts f.origin) store = []

/-- `Kernel.RowsKeepHandleTypes` where no site was taken. -/
def RowsKeepHandleTypes (R : Realized C P Ty) : Prop :=
  ∀ (m : Machine P) (s : StrandId) (st : Strand P) (f : Frame P) (fn j : Nat) (c : Ctx Ty) (a : AState Ty)
    (node : Node Ty) (store : Store) (evs : List RowEvent) (ctl : Control P),
    OrderedFrame R.code R.env m s st f → R.nodeOf f.point = some (fn, j) →
    nodeAt? R.tc R.prog R.pr fn j = some (c, a, node) →
    R.result m st f = .ok store evs ctl →
    handleTypesKeptFrom (keyWidths (R.val m f)) c R.prog (rowStoreBefore R.code m st f) (RowEvent.accesses evs) ctl
      0 0 a node.evs = true

/-- `Kernel.ExitsWalkTheirType` where no site was taken. -/
def ExitsWalkTheirType (R : Realized C P Ty) : Prop :=
  ∀ (m : Machine P) (s : StrandId) (st : Strand P) (f : Frame P) (fn j : Nat) (b : Body Ty) (node : Node Ty)
    (a : AState Ty) (store : Store) (evs : List RowEvent) (ctl : Control P)
    (rel : List (Place × (Owned → List ObjId))),
    OrderedFrame R.code R.env m s st f → R.nodeOf f.point = some (fn, j) → R.prog[fn]? = some b →
    b.nodes[j]? = some node → R.stateAt fn j = some a →
    R.result m st f = .ok store evs ctl → ctl.exitReleases = some rel →
    ∀ (k : Nat) (q : Place) (w : Owned → List ObjId), rel[k]? = some (q, w) →
      (∃ l t, (nodeReleases (ctxAt R.tc (R.pr fn) b j) a node.evs).1[k]? = some (l, t) ∧ w = releaseWalk R.tc t) ∧
      ∀ v, (store.releasedBefore rel k).get? q = some (.owned v) → (w v).Perm v.handles

/-- `Kernel.ReturnedCopiesOwnNothing` where no site was taken. A node's return
is one of the frame's own activation. -/
def ReturnedCopiesOwnNothing (R : Realized C P Ty) : Prop :=
  ∀ (m : Machine P) (s : StrandId) (st : Strand P) (f : Frame P) (fn j : Nat) (b : Body Ty) (store : Store)
    (evs : List RowEvent) (h : List Owned),
    OrderedFrame R.code R.env m s st f → R.nodeOf f.point = some (fn, j) → R.prog[fn]? = some b →
    R.result m st f = .ok store evs (.ret h) →
    ∀ (x : String) (t : Ty) (v : Owned), b.decl? x = some (t, .own) →
      store.root? (.binding f.act x) = some (.owned v) → copyOwnsNothing R.tc t v = true

/-- `Kernel.StartsWalkTheirType` where no site was taken. -/
def StartsWalkTheirType (R : Realized C P Ty) : Prop :=
  ∀ (m : Machine P) (s : StrandId) (st : Strand P) (f : Frame P) (store : Store) (evs : List RowEvent)
    (ctl : Control P), OrderedFrame R.code R.env m s st f → R.result m st f = .ok store evs ctl →
    StartWalkAgrees R.tc R.prog R.nodeOf ctl

/-- `Kernel.RowsAttemptTheirNode` of frames read so. -/
def RowsAttemptTheirNode (R : Realized C P Ty) : Prop :=
  ∀ (m : Machine P) (s : StrandId) (st : Strand P) (f : Frame P) (fn j : Nat) (c : Ctx Ty) (a : AState Ty)
    (node : Node Ty),
    OrderedFrame R.code R.env m s st f → R.nodeOf f.point = some (fn, j) →
    nodeAt? R.tc R.prog R.pr fn j = some (c, a, node) →
    (Code.rowAt R.code f.point f.act).attemptsAll st.reach
      (attemptRealizes c R.prog R.nodeOf st.reach (readFrames R.nodeOf st.frames) (R.val m f) m.store f.readAct
        (rowStoreBefore R.code m st f) a node) m.store [] = true

/-- `Kernel.HeadersMatchTheirStatements` where no site was taken. -/
def HeadersMatchTheirStatements (R : Realized C P Ty) : Prop :=
  ∀ (m : Machine P) (s : StrandId) (st : Strand P) (f : Frame P) (callers : List (Frame P)) (o : ObjId)
    (h : Atomic) (seen : List (Held × Nat)) (next : P) (fn j : Nat) (c : Ctx Ty) (a : AState Ty)
    (node : Node Ty),
    OrderedAt R.code R.env m → m.ended = none → m.strand? s = some st →
    st.pending = [] → st.mode = .atomic o h seen next → h.words[seen.length]? = none →
    (h.held o).any (fun i => m.strands.any fun x => x.id != st.id && x.holding.contains i) = false →
    st.frames = f :: callers →
    R.nodeOf f.point = some (fn, j) → nodeAt? R.tc R.prog R.pr fn j = some (c, a, node) →
    h.readOnly = readOnlyStatement c node ∧ (h.test (seen.map (·.1))).attemptsAll (h.held o)
      (guardRealizes c R.prog R.nodeOf (readFrames R.nodeOf st.frames) (R.val m f) m.store f.readAct a node)
      m.store [] = true

/-- `Kernel.StateContentsFit` where no site was taken. -/
def StateContentsFit (R : Realized C P Ty) : Prop :=
  ∀ m : Machine P, OrderedAt R.code R.env m →
    Reading.StatesFit R.code R.env R.tc R.pr R.prog R.nodeOf m

end

end Kernel.Reading
