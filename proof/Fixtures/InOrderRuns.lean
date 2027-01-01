import Whitefoot.ConcurrencyProof.HandleLeaves
import Whitefoot.OwnProofs.RowPart
import Whitefoot.WalkRealizes
import Whitefoot.OwnProofs.Store
import Whitefoot.OwnProofs.StrandLocal
import Whitefoot.OwnProofs.TypedHandles
import Whitefoot.OwnProofs.MemberConclusions

/-!
# Tests of runs with parallel groups

A code whose groups run in order, or whose first group is taken, meets the
realization relation and every premise about runs of `OwnershipStepsProgress`
where one Boolean test holds at each machine up to the launch that takes a
site (`upTo`). `Tests` lists what the kernel decides of one code, and
`Tests.realizes`, `Tests.provesHolds` and `Tests.stops` give the relation, the
answers and the theorem's conclusion. `liveHeld`, `referencesExist` and
`writesCovered` are the conclusions of `ConsumedNotReused`,
`ValidReferenceExists` and `EffectCover` at one frame.

`Fixtures/MembersRealize.lean` and `Fixtures/ParallelCaseRealizes.lean` use
them of programs.
-/

namespace Probe.InOrderRuns

open Kernel

variable {C P Ty : Type} [Code C P]

/-! ## The machines before a taken launch -/

/-- Whether `node` holds at every machine reached from `m` in fewer than `k`
steps before a launch takes a site, and no such run is longer. -/
def upTo (c : C) (env : Env) (node : Machine P → Bool) : Nat → Machine P → Bool
  | 0, _ => false
  | k + 1, m => node m && (nextMachines c env m).all fun n => n.members.any (·.2.taken) || upTo c env node k n

theorem upTo_reaches {c : C} {env : Env} {node : Machine P → Bool} {m n : Machine P} (path : Reaches c env m n) :
    ∀ {k : Nat}, upTo c env node k m = true → Reaches c env (Machine.start c) m → NoneTaken n → node n = true := by
  induction path with
  | refl m =>
    intro k test _ _
    cases k with
    | zero => cases test
    | succ k => exact (Bool.and_eq_true_iff.mp test).1
  | step m m' n src goes on ih =>
    intro k test start none_
    cases k with
    | zero => cases test
    | succ k =>
      have next := List.all_eq_true.mp (Bool.and_eq_true_iff.mp test).2 m' (mem_nextMachines goes)
      have start' := start.tail goes
      refine ih ((Bool.or_eq_true_iff.mp next).resolve_left fun taken => ?_) start' none_
      obtain ⟨x, mem, yes⟩ := List.any_eq_true.mp taken
      rw [none_.before start' on x mem] at yes
      cases yes

/-! ## The test at one machine -/

variable [PointReading P] [DecidableEq Ty]

/-- Whether `test` holds of each strand about to run a row and of the frame it
runs it at. -/
def running (m : Machine P) (test : Strand P → Frame P → Bool) : Bool :=
  m.ended.isSome || m.strands.all fun st =>
    match st.pending, st.mode, st.frames with
    | [], .run, f :: _ => test st f
    | _, _, _ => true

omit [PointReading P] in
theorem running_at {c : C} {env : Env} {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P}
    {test : Strand P → Frame P → Bool} (all : running m test = true) (run : RunningFrame c env m s st f) :
    test st f = true := by
  obtain ⟨_, live, found, pending, mode, rest, frames⟩ := run
  have found : m.strands.find? (·.id == s) = some st := found
  unfold running at all
  rw [live] at all
  have here := List.all_eq_true.mp ((Bool.or_eq_true_iff.mp all).resolve_left (by decide)) st
    (List.mem_of_find?_eq_some found)
  rw [pending, mode, frames] at here
  exact here

/-- These fixtures supply both obligations independently of the row verdict. -/
def FrozenEvidence (R : Realized C P Ty) : Prop :=
  FrozenValuesFit R ∧ ∀ m, PrefixHandleOrigins R m

theorem FrozenEvidence.noTypes {R : Realized C P Ty} (none_ : ∀ t, R.tc.frozenType t = none) :
    FrozenEvidence R := by
  refine ⟨fun _ _ => FrozenContentsFit.of_no_handles none_, ?_⟩
  intro m s st f run n u cut q o t head
  have absent : ∀ a : Option Ty, a.bind R.tc.frozenType = none := by
    intro a
    cases a <;> simp [none_]
  unfold RowEdit.handleHead at head
  rw [absent] at head
  split at head <;> contradiction

def noStoredHandles (c : C) (m : Machine P) : Bool :=
  (storeHandles m.store).isEmpty && running m fun st f =>
    (Code.rowAt c f.point f.act).attemptsAll st.reach (fun _ u _ => (storeHandles u).isEmpty) m.store []

omit [PointReading P] in
/-- A test of every store a row reaches holds of its store before access `n`. -/
private theorem testedCut {test : Store → Bool} {r : StrandReach} {pt : P} {u : Store} {evs : List RowEvent} {ctl : Control P}
    (n : Nat) (row : Row P) (s : Store) (acc : List RowEvent)
    (checked : row.attemptsAll r (fun _ w _ => test w) s acc = true)
    (ok : execRow r (Row.beforeAccess pt n row) s acc = .ok u evs ctl) :
    test u = true := by
  induction n generalizing row s acc with
  | zero =>
    simp only [Row.beforeAccess, execRow, RowResult.ok.injEq] at ok
    rw [← ok.1]
    exact Row.attempts_here checked
  | succ n ih =>
    cases row <;> simp only [Row.beforeAccess, execRow] at ok
    case outside => cases ok
    case finish =>
      cases ok
      exact Row.attempts_here checked
    all_goals
      simp only [Row.attemptsAll, Bool.and_eq_true] at checked
      repeat' split at ok <;> try contradiction
      all_goals
        refine ih _ _ _ ?_ ok
        obtain ⟨_, rest⟩ := checked
        first
        | (simp only [*] at rest ⊢ <;> exact rest)
        | (simp_all only [reduceCtorEq] <;> exact rest)

omit [PointReading P] [DecidableEq Ty] in
private theorem noHead {tc : TypeCells Ty} {u : Store} {rt : Root → Option Ty} {q : Place} {o : ObjId} {t : Ty}
    (empty : (storeHandles u).isEmpty = true) (head : RowEdit.handleHead tc u rt q = some (o, t)) : False := by
  unfold RowEdit.handleHead at head
  split at head
  · rename_i x _ get _
    have mem := HandleLeaves.Leaf.held (s := u) (p := q) (o := x) get
    rw [List.isEmpty_iff.mp empty] at mem
    cases mem
  · cases head

theorem FrozenEvidence.of_walk {R : Realized C P Ty} {steps : Nat}
    (test : walk R.code R.env (noStoredHandles R.code) (fun a _ => a) (fun _ _ => true)
      steps () (Machine.start R.code) = true) : FrozenEvidence R := by
  have cuts : ∀ m s st f, RunningFrame R.code R.env m s st f →
      ∀ n u, rowStoreBefore R.code m st f n = some u → (storeHandles u).isEmpty = true := by
    intro m s st f run n u cut
    have both := Bool.and_eq_true_iff.mp (walk_reaches test run.1)
    unfold rowStoreBefore at cut
    split at cut
    · cases cut
      exact both.1
    dsimp only at cut
    split at cut
    · rename_i ok
      cases cut
      exact testedCut (test := fun w => (storeHandles w).isEmpty) n _ _ _ (running_at both.2 run) ok
    · cases cut
  have fit : ∀ u rt, (storeHandles u).isEmpty = true → FrozenFits R.tc rt u := by
    intro u rt empty o t found
    exfalso
    induction found with
    | head h => exact noHead empty h
    | nested _ _ _ _ _ ih => exact ih
  exact ⟨fun m ordered => ⟨fun _ _ _ => fit _ _ (Bool.and_eq_true_iff.mp (walk_reaches test ordered.1)).1,
    fun s st f run n u cut => fit _ _ (cuts m s st f run n u cut)⟩,
    fun m s st f run n u cut _ _ _ head => (noHead (cuts m s st f run n u cut) head).elim⟩

/-- Whether a value at a place typed as a handle of a frozen `T` names an object
whose value fits `T` and holds no further handle. -/
def frozenHandleFits (tc : TypeCells Ty) (u : Store) : Option Ty → Option Owned → Bool
  | none, _ => true
  | some T, some (.handle o) =>
    match u.root? (.frozen o) with
    | some (.owned w) => fitsTy tc T w && w.handlePaths.isEmpty
    | _ => false
  | some _, _ => false

/-- Whether each handle stored in `u` at a type of a handle of a frozen object
has its content there, of that type and with no handle in it. -/
def frozenHandlesFit (tc : TypeCells Ty) (rt : Root → Option Ty) (u : Store) : Bool :=
  u.roots.all fun
    | (r, .owned v) => v.handlePaths.all fun l =>
      frozenHandleFits tc u ((RowEdit.addressTy tc u rt ⟨r, l⟩).bind tc.frozenType) (v.at? l)
    | _ => true

/-- The content of a frozen object that such a handle finds. -/
def PlainContent (tc : TypeCells Ty) (u : Store) (o : ObjId) (t : Ty) : Prop :=
  ∃ w, u.root? (.frozen o) = some (.owned w) ∧ fitsTy tc t w = true ∧ w.handlePaths = []

omit [PointReading P] [DecidableEq Ty] in
theorem frozenHandlesFit_head {tc : TypeCells Ty} {u : Store} {rt : Root → Option Ty} {q : Place} {o : ObjId} {t : Ty}
    (fit : frozenHandlesFit tc rt u = true) (head : RowEdit.handleHead tc u rt q = some (o, t)) :
    PlainContent tc u o t := by
  unfold RowEdit.handleHead at head
  split at head
  · rename_i x w get typed
    obtain ⟨v, root, at_⟩ : ∃ v, u.root? q.root = some (.owned v) ∧ v.at? q.path = some (.handle x) :=
      rel_get?_owned (r := q.root) (path := q.path) get
    have all := List.all_eq_true.mp fit _ (StrandLocal.mem_of_root? root)
    have one := List.all_eq_true.mp all _ (HandleTypes.mem_paths _ _ at_)
    change frozenHandleFits tc u ((RowEdit.addressTy tc u rt q).bind tc.frozenType) (v.at? q.path) = true at one
    rw [typed, at_] at one
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj head)
    dsimp only [frozenHandleFits] at one
    split at one
    · rename_i content stored
      obtain ⟨fits, empty⟩ := Bool.and_eq_true_iff.mp one
      exact ⟨content, stored, fits, List.isEmpty_iff.mp empty⟩
    · cases one
  · cases head

/-- `frozenHandlesFit` at the store of a machine for each strand's stack, and at
each store the row of a running frame reaches. -/
def handlesFit (c : C) (tc : TypeCells Ty) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty) (m : Machine P) :
    Bool :=
  (m.strands.all fun st =>
    frozenHandlesFit tc (stackRootTy prog nodeOf (readFrames nodeOf st.frames) m.store) m.store) &&
  running m fun st f => (Code.rowAt c f.point f.act).attemptsAll st.reach
    (fun _ u _ => frozenHandlesFit tc (stackRootTy prog nodeOf (readFrames nodeOf st.frames) u) u) m.store []

omit [DecidableEq Ty] in
/-- The test gives the content fit at a machine. -/
theorem fit_of_handles {c : C} {env : Env} {tc : TypeCells Ty} {prog : OwnProgram Ty} {nodeOf : NodeMap P Ty}
    {m : Machine P} (test : handlesFit c tc prog nodeOf m = true) : FrozenContentsFit c env tc prog nodeOf m := by
  have fit : ∀ u rt, frozenHandlesFit tc rt u = true → FrozenFits tc rt u := by
    intro u rt test o t found
    have next : ∀ x t, PlainContent tc u x t → ∀ v, u.root? (.frozen x) = some (.owned v) →
        ∀ l y e T, v.at? l = some (.handle y) → typeAtPath tc t v l = some e → tc.frozenType e = some T →
          PlainContent tc u y T := by
      rintro x t ⟨w, root, _, none_⟩ v stored l y e T at_ _ _
      rw [stored] at root
      cases root
      have mem := HandleTypes.mem_paths _ _ at_
      rw [none_] at mem
      cases mem
    obtain ⟨w, root, fits, _⟩ := RowEdit.FrozenOccurrence.prove (PlainContent tc u)
      (fun q x t T get addr ty => frozenHandlesFit_head (q := q) test (by simp [RowEdit.handleHead, get, addr, ty]))
      next found
    exact ⟨w, root, fits⟩
  obtain ⟨stores, rows⟩ := Bool.and_eq_true_iff.mp test
  have here : ∀ s st, m.strand? s = some st →
      frozenHandlesFit tc (stackRootTy prog nodeOf (readFrames nodeOf st.frames) m.store) m.store = true :=
    fun _ st found => List.all_eq_true.mp stores st (List.mem_of_find?_eq_some found)
  refine ⟨fun s st found => fit _ _ (here s st found), fun s st f run n u cut => fit _ _ ?_⟩
  unfold rowStoreBefore at cut
  split at cut
  · cases cut
    exact here s st run.2.2.1
  dsimp only at cut
  split at cut
  · rename_i ok
    cases cut
    exact testedCut (test := fun w => frozenHandlesFit tc (stackRootTy prog nodeOf (readFrames nodeOf st.frames) w) w)
      n _ _ _ (running_at rows run) ok
  · cases cut

/-- A control that makes no object and starts no context. -/
def quiet : Control P → Bool
  | .create .. | .start .. => false
  | _ => true

/-- What a row, at a node or at a member's end, keeps of handles and gives the
host. -/
def rowQuiet (c : C) (env : Env) (m : Machine P) (st : Strand P) (f : Frame P) : Bool :=
  match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
  | .ok store _ ctl =>
    quiet ctl && (ctl.hostHandles env f.origin (m.counts f.origin) store).isEmpty &&
      (storeHandles store ++ ctl.carriedHandles).isPerm (storeHandles m.store)
  | .stuck _ => true

/-- Whether each temporary the node releases holds a value of its type. -/
def temporariesFit (k : Ctx Ty) (rels : List (Loc Ty × Ty)) (store : Store) (act : ActId) : Bool :=
  rels.all fun (l, t) =>
    match l with
    | .path ⟨.binding x, []⟩ =>
      (k.body.decl? x).isSome ||
        match store.root? (.binding act x) with
        | some (.owned v) => fitsTy k.tc t v
        | _ => true
    | _ => true

/-- Whether a return leaves no release work in a binding of a copied type. -/
def copiesOwnNothing (k : Ctx Ty) (store : Store) (act : ActId) : Control P → Bool
  | .ret _ => (k.body.params ++ k.body.locals).all fun (x, t, _) =>
    match store.root? (.binding act x) with
    | some (.owned v) => copyOwnsNothing k.tc t v
    | _ => true
  | _ => true

/-- Whether an exit releases as many places as its node does and each walk ends
the handles its value holds. -/
def exitsWalk (rels : List (Loc Ty × Ty)) (known : List (Loc Ty × Ty) → Bool) (store : Store) (ctl : Control P) : Bool :=
  match ctl.exitReleases with
  | none => true
  | some rel =>
    known rels && rel.length == rels.length && (List.range rel.length).all fun i =>
      match rel[i]? with
      | some (q, w) =>
        match (store.releasedBefore rel i).get? q with
        | some (.owned v) => (w v).isPerm v.handles
        | _ => true
      | none => true

/-- The premises about runs at a frame about to run node `(fn, j)`. -/
def nodePremises (c : C) (tc : TypeCells Ty) (prog : OwnProgram Ty) (pr : Nat → Nat → Query Ty → Bool)
    (nodeOf : NodeMap P Ty) (v : Valuation) (ins : Nat → Body Ty → List (Option (AState Ty)))
    (known : List (Loc Ty × Ty) → Bool) (m : Machine P) (st : Strand P) (f : Frame P) (fn j : Nat) : Bool :=
  let row := Code.rowAt c f.point f.act
  match nodeAtIns tc prog pr ins fn j with
  | none => false
  | some (k, a, node) =>
    row.attemptsAll st.reach
        (attemptRealizes k prog nodeOf st.reach (readFrames nodeOf st.frames) v m.store f.readAct
          (rowStoreBefore c m st f) a node) m.store [] &&
      row.attemptsAll st.reach (fun row now _ => savesPrepared f.readAct node row now) m.store [] &&
      match execRow st.reach row m.store [] with
      | .stuck _ => true
      | .ok store evs ctl =>
        let rels := (nodeReleases k a node.evs).1
        edgeMovesFit tc k.body f.readAct st.reach row f.point m.store node.evs (RowEvent.accesses evs) &&
          handleTypesKeptFrom (keyWidths v) k prog (rowStoreBefore c m st f) (RowEvent.accesses evs) ctl 0 0 a node.evs &&
          temporariesFit k rels store f.readAct && copiesOwnNothing k store f.act ctl && exitsWalk rels known store ctl

/-- Whether no strand waits at an atomic statement. -/
def noStatement (m : Machine P) : Bool :=
  m.strands.all fun st => match st.mode with
    | .atomic .. => false
    | _ => true

/-- The test at a machine: the relation's own, the values the environment
gives, one strand's trace, and each premise about runs. -/
def passes (c : C) (env : Env) (tc : TypeCells Ty) (prog : OwnProgram Ty) (pr : Nat → Nat → Query Ty → Bool)
    (nodeOf : NodeMap P Ty) (v : Valuation) (ins : Nat → Body Ty → List (Option (AState Ty)))
    (known : List (Loc Ty × Ty) → Bool) (m : Machine P) : Bool :=
  realizedAt c tc prog pr nodeOf v ins m && m.strands.all (strandValuesFit c env tc prog pr nodeOf v m) &&
    !racesE m.trace.toList && noStatement m &&
    running m fun st f => rowQuiet c env m st f &&
      match nodeOf f.point with
      | some (fn, j) => nodePremises c tc prog pr nodeOf v ins known m st f fn j
      | none => true

/-! ## What the tests give -/

/-- What the kernel decides of a code, its program and one environment, with
the parts that compare functions or answers. -/
structure Tests (R : Realized C P Ty) (v : Valuation) (ins : Nat → Body Ty → List (Option (AState Ty)))
    (known : List (Loc Ty × Ty) → Bool) (steps : Nat) : Prop where
  frozen : FrozenEvidence R
  valuation : R.val = fun _ _ => v
  static : staticPremises R.tc R.pr R.prog = true
  entry : R.nodeOf (Code.entry R.code) = some (0, 0)
  received : EntryRealized R.code R.tc R.prog R.nodeOf
  cells : LawfulCells R.tc
  rebound : noReboundHolders R.tc R.pr R.prog = true
  states : ∀ fn b, R.prog[fn]? = some b → ins fn b = (analyzeBody R.tc (R.pr fn) b).pass.ins
  tested : upTo R.code R.env (passes R.code R.env R.tc R.prog R.pr R.nodeOf v ins known) steps (Machine.start R.code) = true
  /-- The derivation answers no question of separation, and its other answers
  hold where they are asked. -/
  separate : ∀ fn j p q, R.pr fn j (.apart p q) = false
  answers : ProvesHolds R.code R.env R.tc R.pr R.nodeOf R.val
  /-- An exit carries the derived walk of each type its node releases. -/
  walks : ∀ (st : Strand P) (f : Frame P) (s store : Store) (evs : List RowEvent) (ctl : Control P)
    (rel : List (Place × (Owned → List ObjId))) (fn j : Nat) (b : Body Ty) (node : Node Ty) (a : AState Ty),
    execRow st.reach (Code.rowAt R.code f.point f.act) s [] = .ok store evs ctl → ctl.exitReleases = some rel →
    R.nodeOf f.point = some (fn, j) → R.prog[fn]? = some b → b.nodes[j]? = some node → R.stateAt fn j = some a →
    known (nodeReleases (ctxAt R.tc (R.pr fn) b j) a node.evs).1 = true →
    rel.length = (nodeReleases (ctxAt R.tc (R.pr fn) b j) a node.evs).1.length →
    ∀ (k : Nat) (q : Place) (w : Owned → List ObjId), rel[k]? = some (q, w) →
      ∃ l t, (nodeReleases (ctxAt R.tc (R.pr fn) b j) a node.evs).1[k]? = some (l, t) ∧ w = releaseWalk R.tc t
  constants : constantsHeld R.tc R.prog (Machine.start R.code : Machine P).store = true
  named : programPlacesNamed R.tc R.pr R.prog = true
  readOnly : readOnlyStatesKept R.tc R.pr R.prog = true
  results : resultsReceived R.tc R.prog = true
  inputs : releaseInputsFormed R.prog = true
  owners : programReleasesOwners R.tc R.pr R.prog = true
  waits : ∃ waits, WaitsFormed waits R.prog
  literals : literalsWithoutHandles R.prog = true

namespace Tests

variable {R : Realized C P Ty} {v : Valuation} {ins : Nat → Body Ty → List (Option (AState Ty))}
  {known : List (Loc Ty × Ty) → Bool} {steps : Nat}

theorem at_ (h : Tests R v ins known steps) {m : Machine P} (reach : Reaches R.code R.env (Machine.start R.code) m)
    (none_ : NoneTaken m) : passes R.code R.env R.tc R.prog R.pr R.nodeOf v ins known m = true :=
  upTo_reaches reach h.tested (.refl _) none_

theorem parts (h : Tests R v ins known steps) {m : Machine P} (reach : Reaches R.code R.env (Machine.start R.code) m)
    (none_ : NoneTaken m) :
    realizedAt R.code R.tc R.prog R.pr R.nodeOf v ins m = true ∧
      m.strands.all (strandValuesFit R.code R.env R.tc R.prog R.pr R.nodeOf v m) = true ∧
      racesE m.trace.toList = false ∧ noStatement m = true ∧
      running m (fun st f => rowQuiet R.code R.env m st f &&
        match R.nodeOf f.point with
        | some (fn, j) => nodePremises R.code R.tc R.prog R.pr R.nodeOf v ins known m st f fn j
        | none => true) = true := by
  have all := h.at_ reach none_
  simpa only [passes, Bool.and_eq_true, Bool.not_eq_true', and_assoc] using all

theorem frame (h : Tests R v ins known steps) {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P}
    (run : OrderedFrame R.code R.env m s st f) :
    rowQuiet R.code R.env m st f = true ∧
      ∀ fn j, R.nodeOf f.point = some (fn, j) →
        nodePremises R.code R.tc R.prog R.pr R.nodeOf v ins known m st f fn j = true := by
  have here := Bool.and_eq_true_iff.mp (running_at (h.parts run.1.1 run.2).2.2.2.2 run.1)
  refine ⟨here.1, fun fn j at_ => ?_⟩
  have node := here.2
  rw [at_] at node
  exact node

/-- What `rowQuiet` says of a row that ends. -/
theorem quietly (h : Tests R v ins known steps) {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P}
    {store : Store} {evs : List RowEvent} {ctl : Control P} (run : OrderedFrame R.code R.env m s st f)
    (ran : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] = .ok store evs ctl) :
    quiet ctl = true ∧ ctl.hostHandles R.env f.origin (m.counts f.origin) store = [] ∧
      (storeHandles store ++ ctl.carriedHandles).Perm (storeHandles m.store) := by
  have all := (h.frame run).1
  unfold rowQuiet at all
  rw [ran] at all
  simp only [Bool.and_eq_true, List.isEmpty_iff] at all
  exact ⟨all.1.1, all.1.2, List.isPerm_iff.mp all.2⟩

theorem nodeAt (h : Tests R v ins known steps) (fn j : Nat) :
    nodeAtIns R.tc R.prog R.pr ins fn j = nodeAt? R.tc R.prog R.pr fn j :=
  nodeAtIns_eq h.states fn j

/-- What `nodePremises` says of a row, with the attempts first. -/
theorem attempted (h : Tests R v ins known steps) {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P}
    {fn j : Nat} {k : Ctx Ty} {a : AState Ty} {node : Node Ty} (run : OrderedFrame R.code R.env m s st f)
    (at_ : R.nodeOf f.point = some (fn, j)) (found : nodeAt? R.tc R.prog R.pr fn j = some (k, a, node)) :
    (Code.rowAt R.code f.point f.act).attemptsAll st.reach
        (attemptRealizes k R.prog R.nodeOf st.reach (readFrames R.nodeOf st.frames) v m.store f.readAct
          (rowStoreBefore R.code m st f) a node) m.store [] = true ∧
      ∀ store evs ctl, execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] = .ok store evs ctl →
        edgeMovesFit R.tc k.body f.readAct st.reach (Code.rowAt R.code f.point f.act) f.point m.store node.evs
            (RowEvent.accesses evs) = true ∧
          handleTypesKeptFrom (keyWidths v) k R.prog (rowStoreBefore R.code m st f) (RowEvent.accesses evs) ctl
            0 0 a node.evs = true ∧
          temporariesFit k (nodeReleases k a node.evs).1 store f.readAct = true ∧
          copiesOwnNothing k store f.act ctl = true ∧
          exitsWalk (nodeReleases k a node.evs).1 known store ctl = true := by
  have all := (h.frame run).2 fn j at_
  unfold nodePremises at all
  rw [h.nodeAt, found] at all
  simp only [Bool.and_eq_true] at all
  refine ⟨all.1.1, fun store evs ctl ran => ?_⟩
  have rest := all.2
  rw [ran] at rest
  simpa only [Bool.and_eq_true, and_assoc] using rest

omit [Code C P] [PointReading P] in
theorem found_of {fn j : Nat} {b : Body Ty} {node : Node Ty} {a : AState Ty} (body : R.prog[fn]? = some b)
    (atNode : b.nodes[j]? = some node) (state : R.stateAt fn j = some a) :
    nodeAt? R.tc R.prog R.pr fn j = some (ctxAt R.tc (R.pr fn) b j, a, node) := by
  have state' : ((analyzeBody R.tc (R.pr fn) b).pass.ins[j]?).bind id = some a := by
    simpa [Realized.stateAt, Realized.analysis, body] using state
  simp only [nodeAt?, body, state', atNode, ctxAt]

/-- The code realizes its program. -/
theorem realizes (h : Tests R v ins known steps) :
    RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val := by
  rw [h.valuation]
  refine realizes_of_tested h.static h.entry h.received ?_ h.cells h.rebound h.states
    (fun m reach _ none_ => (h.parts reach none_).1) ?_
    (hostValuesFit_of_tested fun m reach _ none_ => (h.parts reach none_).2.1)
  · intro m s st f store evs k w value d n run ran
    exact absurd (h.quietly run ran).1 (by simp [quiet])
  · intro m _ _ _ _ _ _ _ _ fn j _ p q yes
    rw [h.separate fn j p q] at yes
    cases yes

theorem raceFree (h : Tests R v ins known steps) (m : Machine P) (at_ : OrderedAt R.code R.env m) : ¬ Race m.trace := by
  intro race
  have clean := (h.parts at_.1 at_.2).2.2.1
  rw [racesE_of_races race] at clean
  cases clean

theorem attempts (h : Tests R v ins known steps) : RowsAttemptTheirNode R := by
  intro m s st f fn j k a node run at_ found
  rw [h.valuation]
  refine ⟨(h.attempted run at_ found).1, ?_⟩
  have all := (h.frame run).2 fn j at_
  unfold nodePremises at all
  rw [h.nodeAt, found] at all
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp all).1).2

theorem headers (h : Tests R v ins known steps) : HeadersMatchTheirStatements R := by
  intro m s st f callers o header seen next fn j k a node at_ _ found _ mode
  have none_ := List.all_eq_true.mp (h.parts at_.1 at_.2).2.2.2.1 st (List.mem_of_find?_eq_some found)
  rw [mode] at none_
  cases none_

theorem handles (h : Tests R v ins known steps) : RowsKeepHandles R := by
  intro m s st f store evs ctl run ran
  refine ⟨(h.quietly run ran).2.2, fun fn j at_ b node a body atNode state x t mem undeclared w holds => ?_⟩
  have fit := ((h.attempted run at_ (found_of body atNode state)).2 store evs ctl ran).2.2.1
  have one := List.all_eq_true.mp fit _ mem
  simp only [bindingLoc, ctxAt, undeclared, Option.isSome_none, Bool.false_or, holds] at one
  exact one

theorem quietHost (h : Tests R v ins known steps) : HostValuesHoldNoHandle R :=
  fun _ _ _ _ _ _ _ run ran => (h.quietly run ran).2.1

theorem exits (h : Tests R v ins known steps) : ExitsWalkTheirType R := by
  intro m s st f fn j b node a store evs ctl rel run at_ body atNode state ran carries k q w here
  have test := ((h.attempted run at_ (found_of body atNode state)).2 store evs ctl ran).2.2.2.2
  unfold exitsWalk at test
  rw [carries] at test
  simp only [Bool.and_eq_true, beq_iff_eq] at test
  refine ⟨h.walks st f m.store store evs ctl rel fn j b node a ran carries at_ body atNode state test.1.1 test.1.2 k q w here,
    fun x holds => ?_⟩
  have one := List.all_eq_true.mp test.2 k (List.mem_range.mpr (List.getElem?_eq_some_iff.mp here).1)
  rw [here] at one
  dsimp only at one
  rw [holds] at one
  exact List.isPerm_iff.mp one

theorem starts (h : Tests R v ins known steps) : StartsWalkTheirType R := by
  intro m s st f store evs ctl run ran
  have none_ := (h.quietly run ran).1
  cases ctl <;> first | exact True.intro | cases none_

/-- The analysis reaches the node of a frame about to run. -/
theorem known_node (h : Tests R v ins known steps) {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P}
    {fn j : Nat} {b : Body Ty} (run : OrderedFrame R.code R.env m s st f) (at_ : R.nodeOf f.point = some (fn, j))
    (body : R.prog[fn]? = some b) :
    ∃ k a node, nodeAt? R.tc R.prog R.pr fn j = some (k, a, node) ∧ k.body = b ∧ k.tc = R.tc ∧
      b.nodes[j]? = some node := by
  have all := (h.frame run).2 fn j at_
  unfold nodePremises at all
  rw [h.nodeAt] at all
  split at all
  · cases all
  · rename_i k a node found
    refine ⟨k, a, node, found, ?_⟩
    unfold nodeAt? at found
    rw [body] at found
    dsimp only at found
    split at found
    · rename_i atNode
      cases found
      exact ⟨rfl, rfl, atNode⟩
    · cases found

theorem edges (h : Tests R v ins known steps) : EdgeInputs R := by
  refine ⟨h.inputs, fun m st f fn j runs b node body atNode _ store evs ctl ran => ?_⟩
  obtain ⟨given, ⟨s, run⟩, at_⟩ := runs
  have ordered : OrderedFrame R.code R.env m s st f := ⟨run, given.2.2.1.2⟩
  obtain ⟨k, a, node', found, same, _, atNode'⟩ := h.known_node ordered at_ body
  cases atNode.symm.trans atNode'
  rw [← same]
  exact ((h.attempted ordered at_ found).2 store evs ctl ran).1

theorem copies (h : Tests R v ins known steps) : ReturnedCopiesOwnNothing R := by
  intro m s st f fn j b store evs values run at_ body ran x t value declared holds
  obtain ⟨k, a, node, found, same, cells, _⟩ := h.known_node run at_ body
  have test := ((h.attempted run at_ found).2 store evs _ ran).2.2.2.1
  obtain ⟨⟨z, u, mode⟩, there, eq⟩ := Option.map_eq_some_iff.mp declared
  have named : z = x := by simpa using List.find?_some there
  obtain ⟨rfl, _⟩ := Prod.mk.inj eq
  subst named
  unfold copiesOwnNothing at test
  rw [same, cells] at test
  have one := List.all_eq_true.mp test _ (List.mem_of_find?_eq_some there)
  simpa only [holds] using one

theorem contents (h : Tests R v ins known steps) : StateContentsFit R := by
  intro m at_
  have here := (h.parts at_.1 at_.2).1
  have states : m.ended = none → ∀ st ∈ m.strands, strandStatesB R.code R.tc R.prog R.nodeOf m st = true := by
    intro live st mem
    unfold realizedAt at here
    have checked := (Bool.and_eq_true_iff.mp here).2
    rw [live] at checked
    have all := (Bool.or_eq_true_iff.mp checked).resolve_left (by decide)
    exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp all).2 st mem)).1
  exact ⟨fun live st mem => (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (states live st mem)).1).1,
    fun s st f fn j run point => (frameFactsB_spec h.states point (realizedAt_strand here run).2.1).2.1,
    fun live st mem => (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (states live st mem)).1).2⟩

theorem types (h : Tests R v ins known steps) : RowsKeepHandleTypes R := by
  intro m
  refine ⟨?_, h.frozen.2 m⟩
  intro s st f fn j k a node store evs ctl run at_ found ran
  rw [h.valuation]
  exact ((h.attempted run at_ found).2 store evs ctl ran).2.1

/-- The code meets every premise of `OwnershipStepsProgress`, so no strand is
stuck for an ownership reason before a taken launch, nor at it. -/
theorem stops (h : Tests R v ins known steps) : OwnershipStopsIn R.code R.env NoneTaken :=
  ownershipStepsProgress C P Ty R h.realizes h.answers h.constants h.raceFree h.attempts h.headers h.named h.readOnly
    h.results h.handles h.quietHost h.exits h.starts h.edges h.owners h.copies h.waits h.contents h.frozen.1 h.types h.literals

/-- Every machine up to a taken launch meets the premises of chapter 7's
conclusions. -/
theorem premises (h : Tests R v ins known steps) {m : Machine P} (reach : Reaches R.code R.env (Machine.start R.code) m)
    (none_ : NoneTaken m) : R.premises m :=
  InOrder.premises_of_realizes h.realizes h.answers h.constants h.handles h.quietHost h.exits h.starts h.waits
    h.contents h.frozen.1 h.types h.literals reach none_ (h.raceFree m ⟨reach, none_⟩)

/-- `EffectCover` applied to the run: a row writes outside the activation its
frame is read in only what its function's row names. -/
theorem covered (h : Tests R v ins known steps) {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} {fn j : Nat}
    {b : Body Ty} (run : OrderedFrame R.code R.env m s st f) (at_ : R.nodeOf f.point = some (fn, j))
    (body : R.prog[fn]? = some b) {store : Store} {evs : List RowEvent} {ctl : Control P}
    (ran : R.result m st f = .ok store evs ctl) :
    ∀ a ∈ RowEvent.accesses evs, a.writes = true → OutsideActivation f.readAct a.place →
      ∃ e ∈ b.row, e.cat = .writes ∧ ∃ q ∈ R.places m f e.path.place, q.covers a.place = true :=
  effectCover C P Ty R m st f fn j b ⟨h.premises run.1.1 run.2, ⟨s, run.1⟩, at_⟩ body store evs ctl ran

end Tests

/-! ## The conclusions of chapter 7 at one frame -/

/-- Whether each binding the analysis holds live has a value in the store
(`ConsumedNotReused`), and there is one. -/
def liveHeld (a : AState Ty) (store : Store) (act : ActId) : Bool :=
  !a.live.isEmpty && a.live.all fun x => store.holds (Place.binding act x)

/-- The names of the references the analysis holds valid. -/
def validNames (a : AState Ty) : List String := (a.holders.filter (·.invalid.isNone)).map (·.name)

/-- Whether each place a valid reference names is there
(`ValidReferenceExists`), and there is one. -/
def referencesExist (a : AState Ty) (store : Store) (act : ActId) : Bool :=
  !((validNames a).flatMap fun r => heldTargets store (.binding act r)).isEmpty &&
    (validNames a).all fun r => (heldTargets store (.binding act r)).all store.placeExists

/-- Whether each write of `accesses` outside activation `act` is at a place the
row's write entries reach (`EffectCover`), and there is a write at all. -/
def writesCovered (tc : TypeCells Ty) (v : Valuation) (b : Body Ty) (store : Store) (act : ActId)
    (accesses : List Access) : Bool :=
  accesses.any (·.writes) && accesses.all fun a =>
    !a.writes || (match a.place.root with
      | .binding own _ => own == act
      | _ => true) ||
      b.row.any fun e => e.cat == .writes && (selPlaces tc v store act e.path.place).any (·.covers a.place)

/-! ## A captured value that a step changes -/

/-- Whether the next step changes, from the frame that speaks first before it
to the one that does after it, the value of a symbol a valid reference names
that no loop there rebinds. -/
def changesCapture (R : Realized C P Ty) (m : Machine P) : Bool :=
  match stepAt R.code R.env m (.strand []) with
  | none => false
  | some m' => m'.members.all (!·.2.taken) &&
    match m.strand? [], m'.strand? [] with
    | some st, some st' =>
      match speakers st.frames, speakers st'.frames with
      | g :: _, g' :: _ => g'.readAct == g.readAct &&
        match R.nodeOf.stateNode g'.point with
        | some (fn, j) =>
          match R.prog[fn]? with
          | some b =>
            match (analyzeBody R.tc (R.pr fn) b).pass.ins[j]? with
            | some (some a) => a.holders.any fun x => x.invalid.isNone && !(reboundAt b j).contains x.name &&
                x.targets.any fun l => l.syms.any fun i => R.val m' g' i != R.val m g i
            | _ => false
          | none => false
        | none => false
      | _, _ => false
    | _, _ => false

theorem changes_captures {R : Realized C P Ty} {m : Machine P} (reach : Reaches R.code R.env (Machine.start R.code) m)
    (changed : changesCapture R m = true) :
    ¬ CapturesKept R.code R.env R.tc R.pr R.prog R.nodeOf R.val := by
  intro kept
  unfold changesCapture at changed
  split at changed
  · cases changed
  · rename_i m' goes
    obtain ⟨none_, changed⟩ := Bool.and_eq_true_iff.mp changed
    split at changed
    · rename_i st st' found found'
      split at changed
      · rename_i g rest g' rest' first first'
        obtain ⟨same, changed⟩ := Bool.and_eq_true_iff.mp changed
        split at changed
        · rename_i fn j state
          split at changed
          · rename_i b body
            split at changed
            · rename_i a input
              obtain ⟨x, mem, changed⟩ := List.any_eq_true.mp changed
              simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true', List.any_eq_true] at changed
              obtain ⟨⟨valid, free⟩, l, target, i, sym, differ⟩ := changed
              have carried := (kept m m' (.strand []) [] [] st st' g g' reach
                (fun y there => by simpa using List.all_eq_true.mp none_ y there) (by intro no; cases no) goes found
                (by rw [first]; exact List.mem_cons_self) found' (eq_of_beq same)).1 rest' first' fn j b a state body input
              have eq := ((carried.1 x mem valid).2 (by simpa using free)).1 l target i sym
              rw [eq] at differ
              simp at differ
            · cases changed
          · cases changed
        · cases changed
      · cases changed
    · cases changed

end Probe.InOrderRuns
