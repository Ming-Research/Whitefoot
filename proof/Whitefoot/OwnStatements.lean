module

public import Whitefoot.Interface.Relations
public import Whitefoot.Concurrency
public import Whitefoot.Realizes

/-!
# The statements of part L4

The sentences of chapter 7 that state a consequence rather than a judgment,
each written as a closed `Prop`. A statement about runs speaks of any code
that realizes an accepted program (`RealizesProgram`), in a run that keeps
its trace, where the node's answers hold (`ProvesHolds`)
and which has no race (part L12). `lake exe
theorems` says which are proved.
-/

@[expose] public section


namespace Kernel

/-- What a statement about runs is given: code, its environment, the type
property table's cells, the state's derivation at each function's nodes, the
accepted program the code realizes, the node each point of the code realizes,
and the values of the captured symbols at each frame. -/
structure Realized (C P Ty : Type) where
  code : C
  env : Env
  tc : TypeCells Ty
  pr : Nat → Nat → Query Ty → Bool
  prog : OwnProgram Ty
  nodeOf : NodeMap P Ty
  val : Machine P → Frame P → Valuation

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- The machine places a resolved place selects. -/
def selPlaces (tc : TypeCells Ty) (val : Valuation) (st : Store) (act : ActId) (p : RPlace Ty) :
    List Place :=
  ((concretize tc val st act p).map Sel.places).getD []

/-- The context a judgment at node `j` of a body reads. -/
def ctxAt (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (b : Body Ty) (j : Nat) : Ctx Ty :=
  { tc, pr, body := b, node := j, counted := countedAt b j }

namespace Realized

/-- The premises of every statement about a run of the code (`RunPremises`). -/
def premises [PointReading P] (R : Realized C P Ty) (m : Machine P) : Prop :=
  RunPremises R.code R.env R.tc R.pr R.prog R.nodeOf R.val m

/-- Machine `m` of a realized run has strand `st` about to run the row of its
frame `f`, which realizes node `j` of function `fn`. -/
def runs [PointReading P] (R : Realized C P Ty) (m : Machine P) (st : Strand P) (f : Frame P) (fn j : Nat) : Prop :=
  R.premises m ∧ (∃ s, RunningFrame R.code R.env m s st f) ∧ R.nodeOf f.point = some (fn, j)

/-- What the row of frame `f` gives when it executes in `m`. -/
def result (R : Realized C P Ty) (m : Machine P) (st : Strand P) (f : Frame P) : RowResult P :=
  execRow st.reach (Code.rowAt R.code f.point f.act) m.store []

/-- The analysis of function `fn`. -/
def analysis (R : Realized C P Ty) (fn : Nat) : Option (Analysis Ty) :=
  (R.prog[fn]?).map fun b => analyzeBody R.tc (R.pr fn) b

/-- The analysis's state on entry to node `j` of function `fn`. -/
def stateAt (R : Realized C P Ty) (fn j : Nat) : Option (AState Ty) :=
  (R.analysis fn).bind fun an => (an.pass.ins[j]?).bind id

/-- The machine places a resolved place selects at frame `f` of `m`. -/
def places [PointReading P] (R : Realized C P Ty) (m : Machine P) (f : Frame P) (p : RPlace Ty) : List Place :=
  selPlaces R.tc (R.val m f) m.store f.readAct p

end Realized

end

/-! ## What a call's paths name during the call -/

section
variable {Ty : Type}

-- spec WIN-2 bc91ec8c82903150
/-- The part a call that names a window's part may reach: where it names the
slot after the last element it may append, so it reaches each free slot in
turn, and where it names the last element it may remove, so it reaches each
filled one [WIN-2]. -/
def WinPart.duringCall : WinPart → WinPart
  | .next => .free
  | .last => .filled
  | w => w

/-- `WinPart.duringCall` of a part step; every other step as it is. -/
def StepR.duringCall : StepR Ty → StepR Ty
  | .part t w => .part t w.duringCall
  | s => s

/-- Steps with the last one read as a call reaches it. A step below a part is
left as it is, with the part it is below. -/
def stepsDuringCall : List (StepR Ty) → List (StepR Ty)
  | [] => []
  | [s] => [s.duringCall]
  | s :: t :: ss => s :: stepsDuringCall (t :: ss)

/-- `b` is `a`, or `a` as a call reaches it. -/
def StepsReached (a b : List (StepR Ty)) : Prop := b = a ∨ b = stepsDuringCall a

/-- What a path a call names reaches during the whole call, read in the store
the call begins in: a last `next` as `free` and a last `last` as `filled`,
since each names the slot of the moment and a call's appends or removals move
it [WIN-2], and a call's row lists its paths once for all its steps [EFF-2,
EFF-5]. -/
def RPlace.duringCall (p : RPlace Ty) : RPlace Ty := { p with steps := stepsDuringCall p.steps }

/-- `RPlace.duringCall` of a location: of a loop-header summary, on the suffix
below its current target. -/
def Loc.duringCall : Loc Ty → Loc Ty
  | .path p => .path p.duringCall
  | .cover a t suffix crossed => .cover a t (stepsDuringCall suffix) crossed

end

/-- The places a reference that root `r` holds selects in a store. -/
def heldTargets (st : Store) (r : Root) : List Place :=
  ((st.root? r).bind Held.targets).getD []

/-- A place of the storage of an activation other than `act`: a callee
reaches such a place only through a reference. -/
def OutsideActivation (act : ActId) (q : Place) : Prop :=
  ∃ a x, q.root = .binding a x ∧ a ≠ act

/-- Whether activation `act` names the whole state of object `o` in store `s` by
one of `binders`, the bindings of its own atomic statements [SHARE-2]. -/
def OpensState (binders : List String) (s : Store) (act : ActId) (o : ObjId) : Prop :=
  ∃ x ∈ binders, ∃ ks, s.root? (.binding act x) = some (.ref ⟨.state o, []⟩ ks)

/-- A place activation `act` reaches only through a reference its caller passed
it: one of another activation's storage, or of the state of an object that none
of its own atomic statements names. A caller passes a reference into a state it
has open, so an effect row speaks of both [EFF-2]. -/
def PassedIn (binders : List String) (s : Store) (act : ActId) (q : Place) : Prop :=
  OutsideActivation act q ∨ ∃ o, q.root = .state o ∧ ¬ OpensState binders s act o

/-- Whether a binding's name is that of the binding holding the target a
reference parameter was passed on entry (`entryName`). -/
def isEntryName (n : String) : Bool := n.toList.take "$in".toList.length == "$in".toList

/-- Whether a root's entry is no binding of activation `act` that holds the
target a reference parameter was passed on entry, or holds targets, range base
and selector dependencies outside `act`. -/
def passedOutside (act : ActId) : Root × Held → Bool
  | (.binding a n, h) =>
    a != act || !isEntryName n ||
      ((h.targets.getD []).all (outsideAct act) &&
        h.support.places.all (outsideAct act))
  | _ => true

/-- Whether each binding of activation `act` that holds a reference passed to
it on entry holds its targets, base and selector dependencies outside `act`: the binding
that keeps the target a reference parameter was passed on entry, since a
caller passes places of its own storage, a constant's or an object's state,
never a binding of the activation it begins [REF-1], and a self-tail call
passes no reference to storage of the activation it replaces [FN-10]. A
range's base is read by the trace
(`rangePathEnds`) even where the range has no element. -/
def passedRefsOutside (store : Store) (act : ActId) : Bool :=
  store.roots.all (passedOutside act)

/-- Whether every range reference the store holds holds distinct slots of its
base: each element is a slot under the base's slots part, as a range, a page,
a segment and `all` select them [REF-4], and no two are one slot. -/
def rangesWellFormed (store : Store) : Bool :=
  store.roots.all rangeHeldOk

/-- What the references a store holds give the overlap judgment of a frame of
activation `act`, which no judgment at a node states: the targets its
reference parameters were passed on entry lie outside it, so that `rootsApart`
separates them from its own bindings, and so do their bases where they are
ranges (`passedRefsOutside`); and every range reference holds distinct slots
of its base, so that two offsets proved distinct select different elements
(`rangesWellFormed`). -/
def heldWellFormed (store : Store) (act : ActId) : Bool :=
  passedRefsOutside store act && rangesWellFormed store

section
variable {Ty : Type} [DecidableEq Ty]

/-- Whether, in a store and under the values of the captured symbols, every
subscript of a place is below its base's `len` and every range step's end at
most it, including the index bound on a segment: `boundedIn` with the questions'
meaning in the store (`Query.holds`), the bounds as they hold there rather
than as the state proves them. -/
def boundsHold (tc : TypeCells Ty) (val : Valuation) (st : Store) (act : ActId) (p : RPlace Ty) : Bool :=
  boundedIn (fun q => q.holds tc val st act) p


end

/-- OWN-7, line 1: in a realized run, where the judgment at a frame's node
says two resolved places are disjoint, no machine place the one selects
overlaps one the other selects, outside the value of a frozen object
(`Place.clashes`), which two handles may name [SHARE-1]: for places whose subscripts and ranges are
within their bases' `len` in the machine's store, under the run's values of
their captured symbols (`boundsHold`), with each step meeting the shape
conditions at the selection it steps from (`shapedAlong`, `Sel.stepShaped`):
a slot selected by length under a descriptor whose `len` is at most its `cap`,
other slots possibly vacant, a range's ends in order, a positive page size,
and a segment's extent ordered within the element total; in a store whose references the frame
agrees with (`heldWellFormed`, a conjunct of the frame invariant); the cells
are lawful (`LawfulCells`, which `RealizesProgram` holds). A subscript past
`len` selects, through a ring's slot map `(head + i) mod cap`, a slot an
offset below it selects. -/
def OverlapSound : Prop :=
  ∀ (C P Ty : Type) [Code C P] [PointReading P] [DecidableEq Ty] (R : Realized C P Ty) (m : Machine P) (st : Strand P)
    (f : Frame P) (fn j : Nat), R.runs m st f fn j → heldWellFormed m.store f.readAct = true →
    ∀ p q : RPlace Ty, judge R.tc (R.pr fn j) p q = .disjoint →
      boundsHold R.tc (R.val m f) m.store f.readAct p = true → boundsHold R.tc (R.val m f) m.store f.readAct q = true →
      shapedAlong R.tc (R.val m f) m.store f.readAct p = true → shapedAlong R.tc (R.val m f) m.store f.readAct q = true →
      ∀ a ∈ R.places m f p, ∀ b ∈ R.places m f q, a.clashes b = false

/-- OWN-7, lines 4 and 11: where the judgment says one place, the two select
the same machine places; where every position is transparent, and where the
two are equal or disjoint as the exchange reads it (`equalOrDisjoint`)
[OP-11], every pair of them is equal or does not overlap, in a store whose
references the frame agrees with (`heldWellFormed`). It holds in a frozen
object's value too: two handles name one object, and then one place, or two. -/
def SameOrDisjointSound : Prop :=
  ∀ (C P Ty : Type) [Code C P] [PointReading P] [DecidableEq Ty] (R : Realized C P Ty) (m : Machine P) (st : Strand P)
    (f : Frame P) (fn j : Nat), R.runs m st f fn j → heldWellFormed m.store f.readAct = true →
    ∀ p q : RPlace Ty,
      (judge R.tc (R.pr fn j) p q = .same → R.places m f p = R.places m f q) ∧
      (judge R.tc (R.pr fn j) p q = .sameOrDisjoint →
        ∀ a ∈ R.places m f p, ∀ b ∈ R.places m f q, a = b ∨ a.overlaps b = false) ∧
      (equalOrDisjoint p q = true →
        ∀ a ∈ R.places m f p, ∀ b ∈ R.places m f q, a = b ∨ a.overlaps b = false)

/-- OWN-7, line 12: a cover `R.**` overlaps R, every ancestor of R and every
descendant of R, on either side of the judgment. -/
def CoverSound : Prop :=
  ∀ (Ty : Type) [DecidableEq Ty] (tc : TypeCells Ty) (pr : Query Ty → Bool) (a : RPlace Ty)
    (t : Nat × String) (s : List (StepR Ty)) (crossed : PathCrossings) (q : RPlace Ty),
    q.root = a.root → (q.steps <+: a.steps ∨ a.steps <+: q.steps) →
      judgeLoc tc pr (.cover a t s crossed) (.path q) ≠ .disjoint ∧
        judgeLoc tc pr (.path q) (.cover a t s crossed) ≠ .disjoint

/-- WIN-2, line 2: the fixed answers about a window's named parts agree with
the logical offsets the parts select at a `len` within `cap`: parts the
answers separate select no common offset; an offset below `len`, a range
ending at or below `len` or empty, and a page's captured extent are separated
from `next` and `free`; `next` lies in `free` and `last` in `filled`. -/
def WindowPartsSound : Prop :=
  ∀ n c : Nat, n ≤ c →
    (∀ x y : WinPart, partPart x y = .separates → ∀ i ∈ partOffsets x n c, i ∉ partOffsets y n c) ∧
    (∀ i, i < n → i ∉ partOffsets .next n c ∧ i ∉ partOffsets .free n c) ∧
    (∀ lo hi, (hi ≤ n ∨ hi ≤ lo) →
      ∀ i ∈ offsets lo hi, i ∉ partOffsets .next n c ∧ i ∉ partOffsets .free n c) ∧
    (∀ k b, ∀ i ∈ offsets (k * b) (min ((k + 1) * b) n),
      i ∉ partOffsets .next n c ∧ i ∉ partOffsets .free n c) ∧
    (∀ i ∈ partOffsets .next n c, i ∈ partOffsets .free n c) ∧
    (∀ i ∈ partOffsets .last n c, i ∈ partOffsets .filled n c)

/-- WIN-1, line 3: in a realized run, every place that the run-time
resolution (`resolvePlace`) of a subscript the first event of a node names
selects holds a value, where the state proves the subscript below its base's
`len` and the place's other subscripts and ranges within theirs
(`boundedIn`), the variant of each payload step (`variantsProved`), and each
step names its storage's type (`stepsTyped`), and the place names no window
part [TYPE-10]: no program point observes a slot inside a window as empty. -/
def NoHoleObserved : Prop :=
  ∀ (C P Ty : Type) [Code C P] [PointReading P] [DecidableEq Ty] (R : Realized C P Ty) (m : Machine P) (st : Strand P)
    (f : Frame P) (fn j : Nat), R.runs m st f fn j →
    ∀ (b : Body Ty) (node : Node Ty), R.prog[fn]? = some b → b.nodes[j]? = some node →
    ∀ e ∈ node.evs.head?.toList, ∀ p ∈ e.places, ∀ (base : RPlace Ty) (t : Ty) (i : Sym),
      p = base.extend [.index t i] → boundedIn (R.pr fn j) p = true → variantsProved (R.pr fn j) p = true →
      stepsTyped R.tc b p = true → namesPart p = false →
      ∀ sel, resolvePlace R.tc b (R.val m f) m.store f.readAct p = some sel → ∀ q ∈ sel.places, m.store.holds q = true

/-- OWN-1 and OWN-17: in a realized run, every binding the judgment holds
live on entry to a node holds a value there, so no use the judgments admit
reads or consumes a place a consumption left holding no value. -/
def ConsumedNotReused : Prop :=
  ∀ (C P Ty : Type) [Code C P] [PointReading P] [DecidableEq Ty] (R : Realized C P Ty) (m : Machine P) (st : Strand P)
    (f : Frame P) (fn j : Nat), R.runs m st f fn j →
    ∀ (a : AState Ty) (x : String), R.stateAt fn j = some a → x ∈ a.live →
      m.store.holds (Place.binding f.readAct x) = true

/-! ## Inputs the construct table supplies for the releases on one edge -/

section
variable {Ty : Type}

/-- An exit enumerates each binding once, and a consuming selection or
destructuring covers each omitted field once [STOR-3, OWN-13]. That a
self-tail call has no destination is its typing (`evTyped`). Check for reuse before cleanup
[WIN-3] on every projected binding in the graph. The shared node check
uses the same search for the owners identified by `ownRoot`. -/
def releaseEventsFormed : List (Ev Ty) → Bool
  | [] => true
  | e :: es =>
    (match e with
     | .scopeExit scopes => decide scopes.flatten.Nodup
     | .select l _ _ is | .destructure l _ is => !l.consumes || decide is.Nodup
     | _ => true) &&
    (e.operands.all fun
      | .use ⟨.binding x, _ :: _⟩ .move => !writesBinding (e :: es) x
      | _ => true) &&
    releaseEventsFormed es

def releaseInputsFormed (prog : OwnProgram Ty) : Bool :=
  prog.all fun b => b.nodes.all fun node => releaseEventsFormed node.evs

/-- Match the concrete indices to the written field steps down the
actual value. Two variants can have identical payload types. -/
def movePathMatches (tc : TypeCells Ty) : Ty → Owned → List (StepR Ty) → Path → Bool
  | _, _, [], [] => true
  | t, v, s :: ss, i :: is =>
    let selected := match s, v with
      | .field j, _ => i == j
      | .payload k j, .agg _ tag _ => i == j && k == tag
      | _, _ => false
    selected && fieldStepTyped tc t s &&
      match stepTy tc t s, v.at? [i] with
      | some u, some w => movePathMatches tc u w ss is
      | _, _ => false
  | _, _, _, _ => false

/-- The original owner fits immediately before the field move. Nothing
later in the row can change its remaining parts, including through a
reference whose static location is only a cover. -/
def projectedMoveFits (tc : TypeCells Ty) (b : Body Ty) (act : ActId) (store : Store)
    (p : RPlace Ty) (q : Place) (later : List Access) : Bool :=
  match p.root with
  | .binding x =>
    match b.decl? x, store.root? (.binding act x) with
    | some (t, .own), some (.owned v) =>
      q.root == .binding act x && fitsTy tc t v && movePathMatches tc t v p.steps q.path &&
        later.all fun a => !a.writes || a.place.root != q.root
    | _, _ => false
  | _ => false

/-- Consumptions in operand order on a row ending in cleanup. An end
take consumes a slot rather than a written operand. -/
def Ev.edgeTakes (e : Ev Ty) : List (Option (RPlace Ty)) :=
  match e with
  | .pop .. => [none]
  | _ => e.operands.filterMap fun
    | .use p .move => some (some p)
    | _ => none

/-- At each projected move, use the corresponding consumption in the
ordered accesses of the successful row [EXEC-5]. Whole moves already
match their binding by `accessesMatch`. An end take must consume below
the root even if the static location is a cover. -/
def edgeMovesFit {P : Type} (tc : TypeCells Ty) (b : Body Ty) (act : ActId) (reach : StrandReach)
    (row : Row P) (point : P) (initial : Store) (es : List (Ev Ty)) (acc : List Access) : Bool :=
  let takes := es.flatMap Ev.edgeTakes
  let consumed := acc.zipIdx.filter fun a => a.1.kind == .consume
  takes.length == consumed.length && (takes.zip consumed).all fun
    | (none, a, _) => !a.place.path.isEmpty
    | (some p, a, k) =>
      match p.root, p.steps with
      | .binding _, _ :: _ =>
        match execRow reach (Row.beforeAccess point k row) initial [] with
        | .ok before _ _ => projectedMoveFits tc b act before p a.place (acc.drop (k + 1))
        | .stuck _ => false
      | _, _ => true

end

/-- The extra facts about construction and execution needed for STOR-3
on an edge. A control that ends its own step other than a scope exit has
no releases by `nodeFormed`. These facts read no release list. -/
def EdgeInputs {C P Ty : Type} [Code C P] [PointReading P] [DecidableEq Ty] (R : Realized C P Ty) : Prop :=
  releaseInputsFormed R.prog = true ∧
  ∀ (m : Machine P) (st : Strand P) (f : Frame P) (fn j : Nat), R.runs m st f fn j →
    ∀ (b : Body Ty) (node : Node Ty), R.prog[fn]? = some b → b.nodes[j]? = some node →
    (∀ e ∈ node.evs, e.endsStep = true → ∃ scopes, e = .scopeExit scopes) →
    ∀ store evs ctl, R.result m st f = .ok store evs ctl →
      edgeMovesFit R.tc b f.readAct st.reach (Code.rowAt R.code f.point f.act) f.point m.store
        node.evs (RowEvent.accesses evs) = true

/-- The releases a control leaves to its strand on the edge its node leaves by:
a scope exit's, and a self-tail transfer's, which run before the activation it
replaces ends [STOR-3, FN-10]. -/
def Control.exitReleases {P : Type} : Control P → Option (List (Place × (Owned → List ObjId)))
  | .scopeExit _ rel _ | .tail _ _ rel => some rel
  | _ => none

/-- A property of the store and releases immediately after a row that ends in
a scope exit or a self-tail transfer, before the pending releases. Part L2
supplies `EdgeInputs`. -/
def OnReleaseEdge (post : Store → List (Place × (Owned → List ObjId)) → Prop) : Prop :=
  ∀ (C P Ty : Type) [Code C P] [PointReading P] [DecidableEq Ty] (R : Realized C P Ty) (m : Machine P) (st : Strand P)
    (f : Frame P) (fn j : Nat), R.runs m st f fn j → EdgeInputs R →
    ∀ (store : Store) (evs : List RowEvent) (ctl : Control P) (rel : List (Place × (Owned → List ObjId))),
      R.result m st f = .ok store evs ctl → ctl.exitReleases = some rel → post store rel

/-- STOR-3, line 1: the releases a scope exit or a self-tail transfer carries are of distinct places,
each holding a value at that step, so each runs once on its edge. -/
def ReleaseFixedPerEdge : Prop :=
  OnReleaseEdge fun store rel => (rel.map (·.1)).Nodup ∧ ∀ pw ∈ rel, store.holds pw.1 = true

/-- The handles of object `o` a trace gives: its creation's, each share's and
each atomic statement's, which counts as one until it completes. -/
def handlesGiven (t : Array Event) (o : ObjId) : Nat :=
  (t.toList.filter fun e =>
    match e.kind with
    | .create o' | .share o' | .atomicBegin o' => o' == o
    | _ => false).length

/-- The ends of handles of object `o` in a trace. -/
def handlesEnded (t : Array Event) (o : ObjId) : Nat :=
  (t.toList.filter fun e =>
    match e.kind with
    | .handleEnd o' => o' == o
    | _ => false).length

/-- The handles of objects the values of a store's roots are or hold, each as
often as a value holds it, as `handlesHeld` counts the store. -/
def storeHandles (s : Store) : List ObjId := s.roots.flatMap fun x => x.2.handleList

/-- The object whose state, frozen value or word a root is. -/
def Root.object? : Root → Option ObjId
  | .state o | .frozen o | .word o => some o
  | _ => none

/-- The handles the states and values of objects hold, among those a store
holds (`storeHandles`): a shared object's state and a frozen object's value
may both hold handles [SHARE-1]. -/
def stateHandles (s : Store) : List ObjId :=
  s.roots.flatMap fun x => if x.1.object?.isSome then x.2.handleList else []

/-- The handles the bindings of the entry's caller hold, among those a store
holds, where the entry's call brings such bindings (`EntryStart.act`). -/
def EntryStart.callerHandles (start : EntryStart) (s : Store) : List ObjId :=
  s.roots.flatMap fun x =>
    match x.1 with
    | .binding a _ => if start.caller.isEmpty = false ∧ a = ([], 0) then x.2.handleList else []
    | _ => []

/-- Without storage of a caller no handle is held there. -/
theorem EntryStart.callerHandles_nil {start : EntryStart} (none_ : start.caller = []) (s : Store) :
    start.callerHandles s = [] := by
  refine List.flatMap_eq_nil_iff.mpr fun x _ => ?_
  rw [none_]
  split <;> simp

/-- The handles the values a control carries out of its row are or hold,
counted as `handlesHeld` counts the store: what it passes on
(`Control.passes`), the arguments of a tail transfer and of a site's members
among them, and the value a creation moves into its object. -/
def Control.handles {P : Type} (ctl : Control P) : List ObjId :=
  ctl.passes.flatMap Held.handleList ++
    match ctl with
    | .create _ _ v _ _ => v.handles
    | _ => []

/-- The handles carried out of the store include the arguments handed to
the host, which do not pass to another frame of the program. -/
def Control.carriedHandles {P : Type} (ctl : Control P) : List ObjId :=
  ctl.handles ++ match ctl with
    | .host _ args _ _ _ _ | .endExecution _ args _ _ => args.flatMap Owned.handles
    | _ => []

theorem Control.carried_call {P : Type} (entry : P) (args : List (String × Held))
    (dests : List Place) (resume : P) :
    (Control.call entry args dests resume : Control P).carriedHandles = args.flatMap (fun a => a.2.handleList) := by
  simp only [Control.carriedHandles, Control.handles, Control.passes, List.flatMap_map,
    List.append_nil]

theorem Control.carried_tail {P : Type} (entry : P) (args : List (String × Held))
    (rel : List (Place × (Owned → List ObjId))) :
    (Control.tail entry args rel : Control P).carriedHandles = args.flatMap (fun a => a.2.handleList) := by
  simp only [Control.carriedHandles, Control.handles, Control.passes, List.flatMap_map,
    List.append_nil]

theorem Control.carried_start {P : Type} (entry : P) (args : List (String × Held))
    (dest : Option Place) (next : P) (walk : Option (Owned → List ObjId)) :
    (Control.start entry args dest next walk : Control P).carriedHandles = args.flatMap (fun a => a.2.handleList) := by
  simp only [Control.carriedHandles, Control.handles, Control.passes, List.flatMap_map,
    List.append_nil]

theorem Control.carried_ret {P : Type} (results : List Owned) :
    (Control.ret results : Control P).carriedHandles = results.flatMap Owned.handles := by
  simp only [Control.carriedHandles, Control.handles, Control.passes, List.flatMap_map,
    List.append_nil, Held.handleList]

/-- The handles of objects in the values a step's control passes to the host
or takes from it, at origin `o` whose counts are `cs` and over the store the
row leaves: an input's value; a host call's owned arguments, its outcome, the
values it writes and those the places it writes held; and the arguments and
the status of an end by a host call. -/
def Control.hostHandles {P : Type} (env : Env) (o : StrandId) (cs : Counts) (store : Store) :
    Control P → List ObjId
  | .input _ _ => (env.inputs.inputValue o cs.inputs).handleList
  | .host _ args _ _ writes _ =>
    args.flatMap Owned.handles ++ (env.inputs.hostOutcome o cs.hostCalls).handleList ++
      (env.inputs.hostWrites o cs.hostCalls).flatMap Held.handleList ++
      writes.flatMap fun q => ((store.get? q).map Held.handleList).getD []
  | .endExecution _ args status _ => args.flatMap Owned.handles ++ status.handleList
  | _ => []

/-! ## The types of the handles a row hands on -/

section
variable {Ty : Type} [DecidableEq Ty]

/-- The typed handles an event's own accesses found: at each that does not
write and is at a written place, those the value found there holds at the
place's type. A place's resolution reads only words, so the accesses of a
begin and of a further handle find the handle they read and no other. -/
def handlesFound (kw : ReadWidths) (c : Ctx Ty) (st : AState Ty) (before : Nat → Option Store) (accs : List Access)
    (k n : Nat) (e : Ev Ty) : List (ObjId × ObjKind × Ty) :=
  (evAccesses kw c st k e).zipIdx.flatMap fun (sa, i) =>
    match sa.kind, sa.place.bind (c.body.placeTy c.tc), foundAt before accs (n + i) with
    | .write, _, _ => []
    | _, some t, some h => h.typedHandles c.tc t
    | _, _, _ => []

/-- The objects a begin names, each at the kind and content type of the handle
written to read it: the target `o`, read through `h`, and those beside it. Of a
handle with no such type it says nothing. -/
def handlesBegun (tc : TypeCells Ty) (b : Body Ty) (h : RPlace Ty) (g : AtomicHead Ty) (o : ObjId) (hd : Atomic) :
    List (ObjId × ObjKind × Ty) :=
  ((h, o) :: (g.beside.map (·.2)).zip hd.beside).filterMap fun (p, i) =>
    ((b.placeTy tc p).bind tc.object).map (i, ·)

/-- The typed handles an event hands on whose origin its written accesses
do not specify. An operation leaves its value at the last access or passes it
to the creation control. A call, update or start passes arguments in its
control, including the arguments a self-tail call transfers in `.tail`.
Each returned value contributes handles at its result type. A further handle
contributes the object at the kind and content type of the handle it reads, and
a begun statement each object it names (`handlesBegun`). -/
def handlesHandedOn {P : Type} (kw : ReadWidths) (c : Ctx Ty) (prog : OwnProgram Ty) (st : AState Ty)
    (before : Nat → Option Store) (accs : List Access) (ctl : Control P) (k n : Nat) (e : Ev Ty) :
    List (ObjId × ObjKind × Ty) :=
  match e, ctl with
  | .init _ (.op t _), _ | .assign _ (.op t _), _ =>
    ((leftAt before accs (n + (evAccesses kw c st k e).length - 1)).map (·.typedHandles c.tc t)).getD []
  | .share _ (.op t _) _, .create _ _ v _ _ => typedHandles c.tc t v
  | .call f _ _ _ false, .call _ args _ _ | .call f _ _ _ true, .tail _ args _ | .update _ f _ _, .call _ args _ _
  | .start f _ _, .start _ args _ _ _ => handlesPassed c.tc prog f args
  | .ret _ _, .ret vs => (c.body.results.zip vs).flatMap fun (t, v) => typedHandles c.tc t v
  | .handle _ h, .share o _ _ => (((c.body.placeTy c.tc h).bind c.tc.object).map (o, ·)).toList
  | .atomicBegin _ h g, .atomicBegin o hd _ => handlesBegun c.tc c.body h g o hd
  | _, _ => []

/-- Whether each typed handle an event of a node hands on (`handlesHandedOn`)
is one its own accesses found (`handlesFound`). The events are those from
index `k` on, the row having made `n` accesses before them, as
`writesMatchSourcesFrom` counts them. -/
def handleTypesKeptFrom {P : Type} (kw : ReadWidths) (c : Ctx Ty) (prog : OwnProgram Ty) (before : Nat → Option Store)
    (accs : List Access) (ctl : Control P) : Nat → Nat → AState Ty → List (Ev Ty) → Bool
  | _, _, _, [] => true
  | k, n, st, e :: es =>
    (handlesHandedOn kw c prog st before accs ctl k n e).all (handlesFound kw c st before accs k n e).contains &&
      handleTypesKeptFrom kw c prog before accs ctl (k + 1) (n + (evAccesses kw c st k e).length) (evStep c st e).1 es

/-- Whether no operand of a program is a literal that is or holds a handle. No
source literal does; #762 owes this of the bodies part L2 lowers, since a
literal's shape (`fitsTy`) says nothing of the object it names. A named
constant holds none (`Code.consts_static`). -/
def literalsWithoutHandles (prog : OwnProgram Ty) : Bool :=
  prog.all fun b => b.nodes.all fun node => node.evs.all fun e => e.operands.all fun l =>
    l.lit?.all (·.handles.isEmpty)

end

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- What a row step of a running frame does with the handles and the
temporaries its node releases, which part L2's construct table owes, since
realization judges a step's accesses and the shapes of the values it leaves,
not which values it writes: the handles the store holds after the row, with
those its control carries, are, as a multiset, those it held before, so a row
neither makes nor drops a handle; and each owned value it leaves in a
temporary that a release of its node takes, a binding the body does not
declare (an assignment's displaced value, a `..`'s covered field), is of the
shape of that release's type. The permutation applies to every completed
row, including a private definition with no node. -/
def RowsKeepHandlesAt [PointReading P] (R : Realized C P Ty) (m : Machine P) : Prop :=
  ∀ (s : StrandId) (st : Strand P) (f : Frame P) (store : Store)
    (evs : List RowEvent) (ctl : Control P),
    OrderedFrame R.code R.env m s st f →
    R.result m st f = .ok store evs ctl →
    (storeHandles store ++ ctl.carriedHandles).Perm (storeHandles m.store) ∧
    ∀ fn j, R.nodeOf f.point = some (fn, j) →
    ∀ (b : Body Ty) (node : Node Ty) (a : AState Ty), R.prog[fn]? = some b → b.nodes[j]? = some node →
      R.stateAt fn j = some a →
      ∀ (x : String) (t : Ty), ((bindingLoc x : Loc Ty), t) ∈ (nodeReleases (ctxAt R.tc (R.pr fn) b j) a node.evs).1 →
        b.decl? x = none → ∀ v, store.root? (.binding f.readAct x) = some (.owned v) → fitsTy R.tc t v = true

def RowsKeepHandles [PointReading P] (R : Realized C P Ty) : Prop := ∀ m, RowsKeepHandlesAt R m

/-- No value that passes between the program and the host holds a handle of an
object (`Control.hostHandles`): the count of handles knows of the store, the
objects and the strands, and of nothing the host keeps or makes. It is a
premise of the statements that count handles alone. What the host promises
(`HostMeets`) does not give it, since a value of a handle's type is a handle
(`fitsTy`). The declared types of the host functions do: none takes, returns
or writes a value that holds a handle of a shared object [PRE-2]. The
functions of `std::time` that do have bodies and make no host call
(`Prelude/Cancellation.lean`). -/
def HostValuesHoldNoHandleAt (R : Realized C P Ty) (m : Machine P) : Prop :=
  ∀ (s : StrandId) (st : Strand P) (f : Frame P) (store : Store) (evs : List RowEvent)
    (ctl : Control P), OrderedFrame R.code R.env m s st f → R.result m st f = .ok store evs ctl →
    ctl.hostHandles R.env f.origin (m.counts f.origin) store = []

def HostValuesHoldNoHandle (R : Realized C P Ty) : Prop := ∀ m, HostValuesHoldNoHandleAt R m

/-- The typed handles root `r` holds in store `s`, at the type `rt` gives it
(`typedHandles`). -/
def rootHandles (tc : TypeCells Ty) (rt : Root → Option Ty) (s : Store) (r : Root) : List (ObjId × ObjKind × Ty) :=
  match s.root? r, rt r with
  | some h, some t => h.typedHandles tc t
  | _, _ => []

/-- The typed handles the roots of store `s` hold. -/
def storedHandles (tc : TypeCells Ty) (rt : Root → Option Ty) (s : Store) : List (ObjId × ObjKind × Ty) :=
  s.roots.flatMap fun x => rootHandles tc rt s x.1

/-- Whether root `r` of `u`, a store a row begun in `s` leaves after some of
its accesses, holds each typed handle alike a root of `s` does. A state that a
begin has just given a type is as `s` holds it, and a handle `s` holds names
its object at that type. -/
def rootKeepsTypes (tc : TypeCells Ty) (before after : Root → Option Ty) (s u : Store) (r : Root) : Bool :=
  (rootHandles tc after u r).all (storedHandles tc before s).contains ||
    (u.root? r == s.root? r &&
      match r, after r with
      | .state o, some t => (storedHandles tc before s).contains (o, .shared, t)
      | _, _ => false)

/-- Every handle of a frozen object visible at a successful cut of the
row has the identity and content type of one present on entry. A newly
opened state can supply it at the type of the shared handle that opened
that unchanged state. The continuation may have stopped [SHARE-1]. -/
def PrefixHandleOriginsOn (R : Realized C P Ty) (m : Machine P)
    (frames : Strand P → List (Frame P)) (runs : StrandId → Strand P → Frame P → Prop) : Prop :=
  ∀ s st f, runs s st f →
    ∀ n u, rowStoreBefore R.code m st f n = some u →
      ∀ q o t, RowEdit.handleHead R.tc u (stackRootTy R.prog R.nodeOf (frames st) u) q = some (o, t) →
        (∃ p, RowEdit.handleHead R.tc m.store (stackRootTy R.prog R.nodeOf (frames st) m.store) p = some (o, t)) ∨
        ∃ i a, q.root = .state i ∧ u.root? (.state i) = m.store.root? (.state i) ∧
          stackRootTy R.prog R.nodeOf (frames st) u (.state i) = some a ∧
          (i, ObjKind.shared, a) ∈ storedHandles R.tc (stackRootTy R.prog R.nodeOf (frames st) m.store) m.store ∧
          RowEdit.handleHead R.tc m.store (fun r => if r = .state i then some a else none) q = some (o, t)

/-- The origins at every running frame, whether its row completes or stops.
#1225 owes this for each row of the operation and construct tables. Of the
statements about runs only `FrozenContentsFitOfRealization` takes it. -/
def PrefixHandleOrigins [PointReading P] (R : Realized C P Ty) (m : Machine P) : Prop :=
  PrefixHandleOriginsOn R m (fun st => readFrames R.nodeOf st.frames) (RunningFrame R.code R.env m)

/-- Every row step of a running frame hands on only handles its events' own
accesses found, each at the type it was found at (`handleTypesKeptFrom`): in
an operation's result, in the arguments of a call, a self-tail transfer, an
update and a start, in a
returned value, and as the object of a further handle or of a statement begun.
Realization holds these values to their shapes, and a handle's shape does not
say of what kind its object is nor what type it was created at; what an assignment, an exchange, a
selection and an aggregate write, realization follows to what the row found
(`evWrites`). It speaks of one row and of no frame's agreement. The operation
table's rows owe it for the operations, and the construct table for the rest,
in #1225. -/
def RowsKeepHandleTypesAt (R : Realized C P Ty) (m : Machine P) : Prop :=
  ∀ (s : StrandId) (st : Strand P) (f : Frame P) (fn j : Nat) (c : Ctx Ty) (a : AState Ty)
    (node : Node Ty) (store : Store) (evs : List RowEvent) (ctl : Control P),
    OrderedFrame R.code R.env m s st f → R.nodeOf f.point = some (fn, j) →
    nodeAt? R.tc R.prog R.pr fn j = some (c, a, node) →
    R.result m st f = .ok store evs ctl →
    handleTypesKeptFrom (keyWidths (R.val m f)) c R.prog (rowStoreBefore R.code m st f) (RowEvent.accesses evs) ctl
      0 0 a node.evs = true

def RowsKeepHandleTypes (R : Realized C P Ty) : Prop := ∀ m, RowsKeepHandleTypesAt R m

/-- The store a scope exit's `k`th release meets: the row's, each place an
earlier release of the exit names consumed. -/
def Store.releasedBefore (store : Store) (rel : List (Place × (Owned → List ObjId))) (k : Nat) : Store :=
  (rel.take k).foldl (fun s qw => (s.put qw.1 none).getD s) store

/-- Every scope exit and self-tail transfer a step of a running frame ends with carries, as its
`k`th release's walk, the derived walk of the type of its node's `k`th
release, as a function, and that walk ends exactly the handles the value it
meets holds, the value its place holds after the releases before it, which
part L2's construct table owes: the walk is applied to the value the place
holds when the release runs, as a creation's is (`CreationsWalkTheirType`),
and `releasesMatch` compares it at the value the row leaves only; and a value
the row leaves at a place it releases is of no type's shape that realization
judges, the binding having left scope. -/
def ExitsWalkTheirTypeAt (R : Realized C P Ty) (m : Machine P) : Prop :=
  ∀ (s : StrandId) (st : Strand P) (f : Frame P) (fn j : Nat) (b : Body Ty) (node : Node Ty)
    (a : AState Ty) (store : Store) (evs : List RowEvent) (ctl : Control P)
    (rel : List (Place × (Owned → List ObjId))),
    OrderedFrame R.code R.env m s st f → R.nodeOf f.point = some (fn, j) → R.prog[fn]? = some b →
    b.nodes[j]? = some node → R.stateAt fn j = some a →
    R.result m st f = .ok store evs ctl → ctl.exitReleases = some rel →
    ∀ (k : Nat) (q : Place) (w : Owned → List ObjId), rel[k]? = some (q, w) →
      (∃ l t, (nodeReleases (ctxAt R.tc (R.pr fn) b j) a node.evs).1[k]? = some (l, t) ∧ w = releaseWalk R.tc t) ∧
      ∀ v, (store.releasedBefore rel k).get? q = some (.owned v) → (w v).Perm v.handles

def ExitsWalkTheirType (R : Realized C P Ty) : Prop := ∀ m, ExitsWalkTheirTypeAt R m

/-- What a binding still holds when its activation returns owns nothing where
its type is copied, which part L2's construct table owes: a returned value of
such a type is read, not moved, so its binding is live at the return
(`programReleasesOwners`). The type cells are given (`TypeCells`), and
realization judges a returned value by the shape of its type alone, which says
nothing of what the value owns [OWN-1, OWN-16]. -/
def ReturnedCopiesOwnNothing (R : Realized C P Ty) : Prop :=
  ∀ (m : Machine P) (s : StrandId) (st : Strand P) (f : Frame P) (fn j : Nat) (b : Body Ty) (store : Store)
    (evs : List RowEvent) (h : List Owned),
    OrderedFrame R.code R.env m s st f → R.nodeOf f.point = some (fn, j) → R.prog[fn]? = some b →
    R.result m st f = .ok store evs (.ret h) →
    ∀ (x : String) (t : Ty) (v : Owned), b.decl? x = some (t, .own) →
      store.root? (.binding f.act x) = some (.owned v) → copyOwnsNothing R.tc t v = true

/-- Every start a step of a running frame ends with carries the walk
`startResultWalk` gives, compared as a function (`StartWalkAgrees`): the
started context releases a result no binding receives by its derived walk
[WAIT-3], which part L2's construct table owes. `controlMatches` checks only
that the walk is there, since no value of the result exists at the start. -/
def StartsWalkTheirTypeAt (R : Realized C P Ty) (m : Machine P) : Prop :=
  ∀ (s : StrandId) (st : Strand P) (f : Frame P) (store : Store) (evs : List RowEvent)
    (ctl : Control P), OrderedFrame R.code R.env m s st f → R.result m st f = .ok store evs ctl →
    StartWalkAgrees R.tc R.prog R.nodeOf ctl

def StartsWalkTheirType (R : Realized C P Ty) : Prop := ∀ m, StartsWalkTheirTypeAt R m

end

/-- Whether every binding a scope exit of a program's bodies lists is one its
body declares, so that no scope exit ends a temporary, which a release or no
step consumes. -/
def scopesNameDeclared {Ty : Type} (prog : OwnProgram Ty) : Bool :=
  prog.all fun b =>
    b.nodes.all fun node =>
      node.evs.all fun e =>
        match e with
        | .scopeExit scopes => scopes.flatten.all fun x => (b.decl? x).isSome
        | _ => true

/-- Whether a program's graph leaves no owner to a return or to a scope
exit's end, which part L2's construct table owes, putting the scope exits
before the return: after a return's events every own-mode binding the
judgment holds live is of a primitive type, whose values own no allocation
and no handle, or of a type that is copied, whose value is
`ReturnedCopiesOwnNothing`'s; and a scope exit lists only declared bindings
(`scopesNameDeclared`). That a control's result, other than an update's, lands
on a place that owns nothing is the program's form (`resultsLandDead`), and
that a copied update target owns nothing is realization's (`pendingFit`); the
frame invariant reads both. -/
def programReleasesOwners {Ty : Type} [DecidableEq Ty] (tc : TypeCells Ty) (pr : Nat → Nat → Query Ty → Bool)
    (prog : OwnProgram Ty) : Bool :=
  (programEvsAll tc pr prog fun _ b c st e =>
    match e with
    | .ret .. =>
      (evStep c st e).1.live.all fun x =>
        match b.decl? x with
        | some (t, .own) => tc.primitive t || tc.copy t
        | _ => true
    | _ => true) &&
  scopesNameDeclared prog

/-- The host ended the execution: by a termination of its own [HOST-2], or by
a host call that ends it, whose call the strand that makes it records just
before the end (`Control.endExecution`) [EXEC-5]. The entry's return ends its
activation before the execution, and records no host call there. -/
def EndsByHost (t : History) : Prop :=
  (∃ e ∈ t.toList, ∃ status, e.kind = .hostTermination status) ∨
    ∃ (i : Nat) (d e : Event) (name : String) (args : List Owned) (k : Nat), t[i]? = some d ∧ t[i + 1]? = some e ∧
      d.strand = e.strand ∧ d.kind = .hostCall name args k ∧ e.kind = .ended

/-- Clause 2 of `ReleasedExactlyOnce`, at the root's return with handle-free
results: the handles a trace gives, those of the objects that exist before the
entry starts among them, are those it ends, those the states and values of objects
still hold and those the bindings of the entry's caller hold, each as often as
they hold it, and an object whose state or value is still there to hold one has itself
a handle that has not ended.

The entry's caller keeps what it lent: a handle in its storage is its own to
end after the entry returns [PROG-3]. An entry that receives no reference to
such storage leaves none there (`EntryStart.callerHandles_nil`).

A state may hold a handle of its own object, or of an object whose state
leads back to it [SHARE-1]. Such an object's life never ends [EXEC-2], and
the execution returns with these handles, and no others, left. An end by the
host (`EndsByHost`) leaves the outstanding handles in place. -/
def HandlesEndedOrKept {P : Type} (start : EntryStart) (m : Machine P) : Prop :=
  m.ended.isSome = true → (returnedHandles m.ended = []) →
    ¬ EndsByHost m.trace →
    (∀ o, handlesGiven m.trace o = handlesEnded m.trace o + (stateHandles m.store).count o +
      (start.callerHandles m.store).count o) ∧
    ∀ (r : Root) (o : ObjId) (v : Held), r.object? = some o → (r, v) ∈ m.store.roots → v.handleList ≠ [] →
      handlesEnded m.trace o < handlesGiven m.trace o

/-- Clauses 4 and 5 concern the store left by the row, even when its control
cannot take the next step in the input order. -/
def Realized.OwnersReleasedAtRows {C P Ty : Type} [Code C P] [PointReading P] [DecidableEq Ty]
    (R : Realized C P Ty) (m : Machine P) : Prop :=
  ∀ (st : Strand P) (f : Frame P) (fn j : Nat), R.runs m st f fn j →
    ∀ (store : Store) (evs : List RowEvent) (ctl : Control P), R.result m st f = .ok store evs ctl →
      (∀ (ends : List String) (rel : List (Place × (Owned → List ObjId))) (n : P),
        ctl = .scopeExit ends rel n → ∀ r ∈ ends.map (Root.binding f.act), ∀ v, store.root? r = some (.owned v) →
          v.releaseWork = true → (⟨r, []⟩ : Place) ∈ rel.map (·.1)) ∧
      (∀ h, ctl = .ret h → ∀ x v, store.root? (.binding f.act x) = some (.owned v) →
        v.releaseWork = false) ∧
      (∀ entry args rel, ctl = .tail entry args rel → ∀ x v, store.root? (.binding f.act x) = some (.owned v) →
        v.releaseWork = true → Place.binding f.act x ∈ rel.map (·.1))

/-- STOR-3, line 1, and OWN-1: in a realized run each handle and each
allocation an owned value holds is ended or freed once.

- No handle is ended twice, and when the execution has ended by the root
  context's return, its results holding no handles, every handle has been ended
  exactly once but those the entry's caller holds in the storage it lent and
  those the states and values of objects hold, whose objects
  have a handle left (`HandlesEndedOrKept`): beside the caller's storage, a
  cycle of handles through states
  is the one way a handle is left. An execution the host terminates or a host
  call ends ends with its handles as they are [HOST-2, EXEC-5], so the clause
  speaks of neither (`EndsByHost`); `Report.releasedOnce`
  (`Fixtures/Lowering.lean`) checks the balance on ordinary returns,
  counting any returned handles as well.
- Every free of allocations is a release's: it comes just after, and by the
  strand of, a consumption of the place whose value owned them. A consumption
  leaves that place holding no value, so no allocation is freed twice.
- No owner of an allocation or a handle is lost: every root a scope exit ends
  that holds a value owning one is among the places the exit releases, so is
  every such binding of an activation a self-tail transfer replaces, and no
  binding of an activation that returns holds such a value.

Allocations have no identity in the machine, so that an allocation is freed
once is read from the values that own it. Realization does not say which
values a step writes, where a walk is applied after the row, or that a return
leaves no owner behind, so the statement takes five premises part L2's
construct table owes, and a sixth on the values that pass to and from the
host, which hold no handle (`HostValuesHoldNoHandle`). The five: its rows keep the handles the store holds
(`RowsKeepHandles`), its scope exits and its starts carry their types' walks,
the first of which end exactly the handles of the values they meet
(`ExitsWalkTheirType`, `StartsWalkTheirType`), its
graphs leave no owner to a return or a scope exit's end
(`programReleasesOwners`), and a value of a copied type that a return leaves
in a binding owns nothing (`ReturnedCopiesOwnNothing`). That no edge drops an
owner and no control's write overwrites one is the program's form
(`scopesClosed`, `resultsLandDead`) and, for an update, that its target is
consumed (`targetConsumed`) or holds a copy that owns nothing (`pendingFit`).
`R.premises` and realization carry these. -/
def ReleasedExactlyOnce : Prop :=
  ∀ (C P Ty : Type) [Code C P] [PointReading P] [DecidableEq Ty] (R : Realized C P Ty) (m : Machine P),
    R.premises m → RowsKeepHandles R → HostValuesHoldNoHandle R → ExitsWalkTheirType R → StartsWalkTheirType R →
    programReleasesOwners R.tc R.pr R.prog = true → ReturnedCopiesOwnNothing R →
    (∀ o, handlesEnded m.trace o ≤ handlesGiven m.trace o) ∧
    HandlesEndedOrKept (Code.entryStart (P := P) R.code) m ∧
    (∀ (i n : Nat) (e : Event), m.trace[i]? = some e → e.kind = .free n →
      ∃ (d : Event) (a : Access), 0 < i ∧ m.trace[i - 1]? = some d ∧ d.strand = e.strand ∧
        d.kind = .access a ∧ a.kind = .consume) ∧
    R.OwnersReleasedAtRows m

/-- STOR-3, lines 6 and 7: in a realized run each release a scope exit or a
self-tail transfer carries walks the value by the derived walk of the type of the place the
node releases, and each object's end of life walks its state by the walk of
its state's type. -/
def ReleaseWalkOrder : Prop :=
  ∀ (C P Ty : Type) [Code C P] [PointReading P] [DecidableEq Ty] (R : Realized C P Ty) (m : Machine P),
    R.premises m →
    (∀ o w, (o, w) ∈ m.walks → ∃ t, w = releaseWalk R.tc t) ∧
    ∀ (st : Strand P) (f : Frame P) (fn j : Nat), R.runs m st f fn j →
      ∀ (store : Store) (evs : List RowEvent) (ctl : Control P) (rel : List (Place × (Owned → List ObjId))),
        R.result m st f = .ok store evs ctl → ctl.exitReleases = some rel →
        ∀ (b : Body Ty) (node : Node Ty) (a : AState Ty), R.prog[fn]? = some b → b.nodes[j]? = some node →
          R.stateAt fn j = some a →
          ∀ (k : Nat) (q : Place) (w : Owned → List ObjId), rel[k]? = some (q, w) →
            ∃ l t, (nodeReleases (ctxAt R.tc (R.pr fn) b j) a node.evs).1[k]? = some (l, t) ∧
              ∀ v, store.get? q = some (.owned v) → w v = releaseWalk R.tc t v

/-- No derived release has a type declared nodrop [PROV-6, PROV-7]. Each
release has drop or is the remaining node of an owner consumed by a written
field move [WIN-3], listed last by `siblingReleases`. Its original type
may lack drop through the part the program took. -/
def NodropNeverReleased : Prop :=
  ∀ (Ty : Type) [DecidableEq Ty] (tc : TypeCells Ty) (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty),
    accepted tc pr prog = true → ∀ fn b, prog[fn]? = some b →
    ∀ j (node : Node Ty) (a : AState Ty), b.nodes[j]? = some node →
      ((analyzeBody tc (pr fn) b).pass.ins[j]?).bind id = some a →
      ∀ lt ∈ (nodeReleases (ctxAt tc (pr fn) b j) a node.evs).1,
        tc.declaredNodrop lt.2 = false ∧
          (tc.drop lt.2 = true ∨
            ∃ e ∈ node.evs, ∃ p, Leaf.use p .move ∈ e.operands ∧
              (siblingReleases (ctxAt tc (pr fn) b j) p).getLast? = some lt)

/-- STOR-3, line 9: over a finite description of types closed under owned
parts, the traversal of the derived release reads each type once and reads
every owned part type of each type it reads. -/
def ReleaseTraversalTerminates : Prop :=
  ∀ (Ty : Type) [DecidableEq Ty] (tc : TypeCells Ty) (univ : List Ty) (t : Ty),
    t ∈ univ → (∀ u ∈ univ, ∀ w ∈ ownedPartTypes tc u, w ∈ univ) →
      (typeTraversal tc (traversalFuel tc univ) [t] []).Nodup ∧
      t ∈ typeTraversal tc (traversalFuel tc univ) [t] [] ∧
      ∀ u ∈ typeTraversal tc (traversalFuel tc univ) [t] [],
        ∀ w ∈ ownedPartTypes tc u, w ∈ typeTraversal tc (traversalFuel tc univ) [t] []

/-- REF-1, line 14: the loop-header summaries settle within the bound
`summaryFuel` gives, with no pass count that could decide a verdict. -/
def HeaderSummaryConverges : Prop :=
  ∀ (Ty : Type) [DecidableEq Ty] (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (b : Body Ty),
    (analyzeBody tc pr b).converged = true

/-- REF-1, lines 11 to 16: on entry to a loop head, a reference variable a
continuing path of the loop may rebind has at most one location of each root,
and the key sets it depends on have at most one place of each root [PRE-1],
whatever the edges deliver and the summary holds. -/
def HeaderOneDescription : Prop :=
  ∀ (Ty : Type) [DecidableEq Ty] (c : Ctx Ty) (ps : List (AState Ty)) (summary : List (Holder Ty)),
    ∀ x ∈ (passInput c ps summary).1.holders, x.name ∈ reboundAt c.body c.node →
      (x.targets.map Loc.root).Nodup ∧
        ∀ d ∈ x.dependencies, ∀ e ∈ x.dependencies, d.selector.root = e.selector.root → d.selector = e.selector

/-- REF-1, lines 11 to 15: in a realized run, every place a reference
variable the header's settled description holds valid selects at a loop
header lies under a location of that description. A reference the loop's body
ended still holds the place it was formed with, which its location may no
longer select, and no use of it is accepted. -/
def HeaderSummaryCovers : Prop :=
  ∀ (C P Ty : Type) [Code C P] [PointReading P] [DecidableEq Ty] (R : Realized C P Ty) (m : Machine P) (st : Strand P)
    (f : Frame P) (fn h : Nat), R.runs m st f fn h →
    ∀ (b : Body Ty) (a : AState Ty), R.prog[fn]? = some b → h ∈ heads b → R.stateAt fn h = some a →
      ∀ hd ∈ a.holders, hd.invalid = none → ∀ q ∈ heldTargets m.store (.binding f.readAct hd.name),
        ∃ l ∈ hd.targets, concretizesB R.tc (R.val m f) m.store f.readAct l q = true

/-- REF-2, line 3: in a realized run, every place a reference the judgment
holds valid on entry to a node selects exists there. -/
def ValidReferenceExists : Prop :=
  ∀ (C P Ty : Type) [Code C P] [PointReading P] [DecidableEq Ty] (R : Realized C P Ty) (m : Machine P) (st : Strand P)
    (f : Frame P) (fn j : Nat), R.runs m st f fn j →
    ∀ (an : Analysis Ty) (r : String), R.analysis fn = some an → staticValid an j r = true →
      ∀ q ∈ heldTargets m.store (.binding f.readAct r), m.store.placeExists q = true

/-- REF-2, line 4: a write at a reference's path or below it, on the same
root, ends nothing, judged over the static paths and over the machine's
places alike. -/
def ContentWriteKeepsValidity : Prop :=
  (∀ (Ty : Type) [DecidableEq Ty] (tc : TypeCells Ty) (pr : Query Ty → Bool) (w t : RPlace Ty),
    w.root = t.root → t.steps <+: w.steps → mayProperPrefix tc pr (.path w) (.path t) = false) ∧
  (∀ w t : Place, t.covers w = true → invalidates machineRel (.write w) t = false)

/-- REF-3, and the machine's values [EXEC-1]: no value holds a reference, an
`Owned` having no reference constructor, and a return gives a value
(`Control.ret`); in a realized run every reference a step writes into a root
is a binding of the step's own activation, so no reference leaves the
function that formed or received it. -/
def NoReferenceInValues : Prop :=
  ∀ (C P Ty : Type) [Code C P] [PointReading P] [DecidableEq Ty] (R : Realized C P Ty) (m : Machine P) (st : Strand P)
    (f : Frame P) (fn j : Nat), R.runs m st f fn j →
    ∀ (store : Store) (evs : List RowEvent) (ctl : Control P), R.result m st f = .ok store evs ctl →
      ∀ (r : Root) (ts : List Place) (base : RefSupport), RowEvent.refBind r ts base ∈ evs →
        ∃ x, r = .binding f.readAct x

/-- Resolve the base and read its length in the same store, just before
the final page formation [REF-4]. -/
def pageBaseLen {Ty : Type} [DecidableEq Ty] (c : Ctx Ty) (val : Valuation) (act : ActId)
    (before : Nat → Option Store) (input : AState Ty) (evs : List (Ev Ty)) (base : RPlace Ty) :
    Option (Place × Nat) := do
  let pre := capturesThrough c val act before input evs.dropLast
  let s ← before pre.accesses
  let .one q ← resolveFormation c val s act pre.refs base | none
  let n ← wordAt s q Layout.len
  return (q, n)

/-- REF-4, lines 3 and 5: in a realized run, the range reference a formation
binds holds `hi - lo` elements, and a page reference the elements of its
captured extent `[k * B, min((k + 1) * B, len))`. The page's base is the
one selected after the preceding bindings and descriptor writes of the node. -/
def RangeLenIsDifference : Prop :=
  ∀ (C P Ty : Type) [Code C P] [PointReading P] [DecidableEq Ty] (R : Realized C P Ty) (m : Machine P) (st : Strand P)
    (f : Frame P) (fn j : Nat), R.runs m st f fn j →
    ∀ (b : Body Ty) (node : Node Ty), R.prog[fn]? = some b → b.nodes[j]? = some node →
    ∀ (store : Store) (evs : List RowEvent) (ctl : Control P), R.result m st f = .ok store evs ctl →
      (∀ r base lo hi, node.evs.getLast? = some (.formRange r base lo hi) →
        ∃ q es ks, store.root? (.binding f.readAct r) = some (.range q es ks) ∧ es.length = R.val m f hi - R.val m f lo) ∧
      (∀ r (base : RPlace Ty) t k, node.evs.getLast? = some (.formRef r (base.extend [.page t k])) →
        ∃ q es n ks, store.root? (.binding f.readAct r) = some (.range q es ks) ∧
          ((R.stateAt fn j).bind fun input =>
            pageBaseLen (ctxAt R.tc (R.pr fn) b j) (R.val m f) f.readAct
              (rowStoreBefore R.code m st f) input node.evs base) = some (q.toPlace, n) ∧
          es.length = min ((R.val m f k + 1) * R.tc.pageSize t) n - R.val m f k * R.tc.pageSize t)

/-- REF-2, line 1: in a realized run, a reference the static judgment holds
valid on entry to a node is valid there by the trace (`refValid`), the
relation language's reading of the same rule. -/
def StaticValidityIsRefValid : Prop :=
  ∀ (C P Ty : Type) [Code C P] [PointReading P] [DecidableEq Ty] (R : Realized C P Ty) (m : Machine P) (st : Strand P)
    (f : Frame P) (fn j : Nat), R.runs m st f fn j →
    ∀ (an : Analysis Ty) (r : String), R.analysis fn = some an → staticValid an j r = true →
      refValid m.trace (.binding f.readAct r) = true

/-- REF-1, line 6: in a realized run, the run-time resolution of a place the
first event of a node names (`resolvePlace`) selects only machine places one
of its static locations selects. -/
def ResolveAgreesWithConcretize : Prop :=
  ∀ (C P Ty : Type) [Code C P] [PointReading P] [DecidableEq Ty] (R : Realized C P Ty) (m : Machine P) (st : Strand P)
    (f : Frame P) (fn j : Nat), R.runs m st f fn j →
    ∀ (b : Body Ty) (node : Node Ty) (a : AState Ty), R.prog[fn]? = some b → b.nodes[j]? = some node →
      R.stateAt fn j = some a →
      ∀ e ∈ node.evs.head?.toList, ∀ p ∈ e.places, ∀ sel,
        resolvePlace R.tc b (R.val m f) m.store f.readAct p = some sel →
        ∀ q ∈ sel.places, ∃ l ∈ resolve a p, concretizesB R.tc (R.val m f) m.store f.readAct l q = true

-- spec OWN-9 31d9bc4c6e01176b
/-- OWN-9: in a realized run, for the duration of a call, an atomic update's
included, every write the callee's step makes to storage outside its own
activation is under a place the call's substituted row declares written, so a
place the call only reads is read-only for that duration. The call is the
step of a running frame `g₀` whose row ends in the call or update its node's
last event makes. Its duration is every step after which the strand stays
deeper than the caller's frame (`ReachesAbove`), a self-tail transfer of the
callee keeping the depth, and the callee's step is that of a running frame
read in the activation of the frame directly above the caller's: that frame's
own, or a member's of a group it launched [PAR-1]. The call's written paths are its
callee's `writes` entries, substituted with its arguments (`writesFromRows`,
a premise of `RealizesProgram` and a clause of the two views' agreement,
`viewsAgree`). Each selects its
places in the store the calling row leaves, under the caller's valuation
there: EFF-5 gives each index of a substituted path its value once, at the
call. -/
def CallAliasing : Prop :=
  ∀ (C P Ty : Type) [Code C P] [PointReading P] [DecidableEq Ty] (R : Realized C P Ty) (m₀ m₁ m : Machine P)
    (s : StrandId) (st₀ st : Strand P) (g₀ f : Frame P) (fn' j' fn j : Nat) (store₀ : Store)
    (evs₀ : List RowEvent) (entry resume : P) (args : List (String × Held)) (dests : List Place)
    (b' : Body Ty) (node' : Node Ty) (e : Ev Ty) (callee : Nat) (writes : List (RPlace Ty)),
    RunningFrame R.code R.env m₀ s st₀ g₀ → R.nodeOf g₀.point = some (fn', j') →
    R.result m₀ st₀ g₀ = .ok store₀ evs₀ (.call entry args dests resume) →
    R.prog[fn']? = some b' → b'.nodes[j']? = some node' → node'.evs.getLast? = some e →
    e.callee = some (callee, writes) →
    stepBy R.code R.env m₀ s = some m₁ → ReachesAbove R.code R.env s st₀.frames.length m₁ m →
    R.runs m st f fn j → RunningFrame R.code R.env m s st f →
    (∃ (above : List (Frame P)) (h : Frame P) (below : List (Frame P)), st.frames = above ++ h :: below ∧
      below.length = st₀.frames.length ∧ h.act = f.readAct) →
    ∀ (store : Store) (evs : List RowEvent) (ctl : Control P), R.result m st f = .ok store evs ctl →
      ∀ a ∈ RowEvent.accesses evs, a.writes = true → OutsideActivation f.readAct a.place →
        ∃ w ∈ writes, ∃ q ∈ selPlaces R.tc (R.val m₀ g₀) store₀ g₀.readAct w, q.covers a.place = true

/-- The effect-cover lemma: in a realized run, every write a step makes to
a binding of another activation (`OutsideActivation`) is under a place a
`writes` entry of its function's effect row names there. A write rooted at
an object's state is not among these. The `rowsCover` premise of
`RealizesProgram` checks resolution [REF-1] and coverage [EFF-1, EFF-2].
`rowsCover_of_views` derives it from the accesses part L6 judges where the
two views of the program agree. The same
selected place gives the cover below an entry target in `WritesUnderRow`. -/
def EffectCover : Prop :=
  ∀ (C P Ty : Type) [Code C P] [PointReading P] [DecidableEq Ty] (R : Realized C P Ty) (m : Machine P) (st : Strand P)
    (f : Frame P) (fn j : Nat) (b : Body Ty), R.runs m st f fn j → R.prog[fn]? = some b →
    ∀ (store : Store) (evs : List RowEvent) (ctl : Control P), R.result m st f = .ok store evs ctl →
      ∀ a ∈ RowEvent.accesses evs, a.writes = true → OutsideActivation f.readAct a.place →
        ∃ e ∈ b.row, e.cat = .writes ∧ ∃ q ∈ R.places m f e.path.place, q.covers a.place = true

end Kernel
