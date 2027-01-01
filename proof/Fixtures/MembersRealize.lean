import Fixtures.InOrderRuns
import Fixtures.LoweringWalks
import Fixtures.OwnershipAtomicRealizes
import Whitefoot.OwnProofs.MemberRows
import Whitefoot.WalkTests
import Whitefoot.SafetyProof.Assembly
import Whitefoot.SafetyProof.PrefixMembers

/-!
# Parallel groups whose members run in order realize their programs

The lowering of `Lowering.lean` with parallel groups (`Grouped`). The node
before a run of calls launches it, and each call runs in an activation of its
own that reads the launching activation's bindings [PAR-1]. Three programs run
their groups in order:

- `movesOwner`: the first member moves a box that no later member uses;
- `insideCall`: three members inside a called function that returns a result,
  one of which passes on the function's reference parameter;
- `keepsReference`: a reference to a slot at a captured index, formed before
  the group and read after it.

Each realizes its program and meets every premise about runs that
`OwnershipStepsProgress` takes (`Tests`). At each member's entry the bindings
of the launching activation satisfy chapter 7's conclusions, and the same
checks fail on a store or an access changed in one respect. A valuation that
changes the captured index at a member's end breaks `CapturesKept`. At the
member that moves the box, chapter 9's write cover holds, and does not where
the member is read in its own activation (`member_cover`).
-/

namespace Probe.MembersRealize

open Kernel OwnFixture Probe.InOrderRuns

/-! ## The lowering with parallel groups -/

/-- A point of the lowering; a member's call, with the activation that launched
it; or the member's end after that call. -/
inductive GPt where
  | own (p : Pt)
  | member (p : Pt) (starter : ActId)
  | done (p : Pt) (starter : ActId)
  deriving DecidableEq, Repr

instance : PointReading GPt where
  act
    | .own _, own => own
    | .member _ a, _ | .done _ a, _ => a
  statement
    | .own p | .member p _ | .done p _ => .own p
  plain
    | .own _ => true
    | _ => false
  plain_act pt a h := by cases pt <;> first | rfl | cases h

/-- A lowered program with, for each node that launches a group, the nodes of
its members in order, each with a binding the launch refers the member to. -/
structure Grouped where
  low : Lowered
  launches : List (Pt × List (Nat × String))

/-- The node a node's first edge goes to. -/
def Grouped.after (G : Grouped) (p : Pt) : Pt :=
  (p.1, ((G.low.prog[p.1]?.bind (·.nodes[p.2]?)).bind (·.succ[0]?)).getD 0)

/-- A control of the lowering, its entries at `entry` and the points it goes on
at at `next`. The lowering itself launches no group. -/
def placed (entry next : Pt → GPt) : Control Pt → Control GPt
  | .goto p => .goto (next p)
  | .call e args dests p => .call (entry e) args dests (next p)
  | .ret rs => .ret rs
  | .tail e args rel => .tail (entry e) args rel
  | .start e args dest p walk => .start (entry e) args dest (next p) walk
  | .join p => .join (next p)
  | .joinOne dest p => .joinOne dest (next p)
  | .overlap _ cells p => .overlap [] cells (next p)
  | .create kind walk v dest p => .create kind walk v dest (next p)
  | .share o dest p => .share o dest (next p)
  | .close handle dest p => .close handle dest (next p)
  | .scopeExit ends rel p => .scopeExit ends rel (next p)
  | .atomicBegin o header p => .atomicBegin o header (next p)
  | .atomicEnd p => .atomicEnd (next p)
  | .host name args waits dest writes p => .host name args waits dest writes (next p)
  | .input dest p => .input dest (next p)
  | .endExecution name args status dest => .endExecution name args status dest

theorem placed_exits (entry next : Pt → GPt) (ctl : Control Pt) :
    (placed entry next ctl).exitReleases = ctl.exitReleases := by
  cases ctl <;> rfl

def Grouped.rowAt (G : Grouped) : GPt → ActId → Row GPt
  | .own p, act =>
    match G.launches.lookup p with
    | some ms => .finish (.overlap
        (ms.map fun (j, x) => (.member (p.1, j) act, [("%member", .ref (Place.binding act x))])) []
        (.own (G.after (p.1, (ms.getLast?.map (·.1)).getD 0))))
    | none => InOrder.row (placed .own .own) (G.low.rowAt p act)
  | .member p starter, _ => InOrder.row (placed .own fun _ => .done p starter) (G.low.rowAt p starter)
  | .done _ _, _ => .finish (.ret [])

instance : Code Grouped GPt where
  entry _ := .own (0, 0)
  rowAt G pt act := G.rowAt pt act

/-- A member's call is at its statement's node, and its end at the state the
next statement starts from. -/
def Grouped.layout (G : Grouped) : NodeMap GPt T where
  node
    | .own p | .member p _ => some p
    | .done _ _ => none
  memberEnd
    | .done p _ => some (G.after p)
    | _ => none

def Grouped.run (G : Grouped) (env : Env := {}) : Realized Grouped GPt T :=
  ⟨G, env, cells, G.low.pr, G.low.prog, G.layout, fun _ _ => Sym.own⟩

/-! ## The walks an exit carries -/

/-- The releases an exit carries are the given ones. -/
def ExitsWith (rel : List (Place × (Owned → List ObjId))) (ctl : Control Pt) : Prop :=
  ∀ r, ctl.exitReleases = some r → r = rel

theorem exits_none {rel : List (Place × (Owned → List ObjId))} {ctl : Control Pt} (none_ : ctl.exitReleases = none) :
    ExitsWith rel ctl := by
  intro r h
  rw [none_] at h
  cases h

theorem exits_call (rel : List (Place × (Owned → List ObjId))) (L : Lowered) (f : Nat) (hs : List Held)
    (dest : List Place) (next : Pt) : ExitsWith rel (callControl L f hs dest next) := by
  unfold callControl
  split
  · exact exits_none rfl
  · dsimp only
    split <;> exact exits_none rfl

theorem exits_lastRow (L : Lowered) (c : Ctx T) (b : Body T) (fn : Nat) (act : ActId) (node : Node T)
    (st : AState T) (rel : List (Place × (Owned → List ObjId))) (ends : List String) (k : Nat) (e : Ev T) :
    RowFinishes (ExitsWith rel) (lastRow L c b fn act node st rel ends k e) := by
  unfold lastRow
  dsimp only
  split <;> first
    | exact .finish _ (exits_none rfl)
    | exact .finish _ fun _ h => (Option.some.inj h).symm
    | exact fin_argsRow _ _ fun _ => .finish _ (exits_call _ _ _ _ _ _)
    | exact fin_resolveRow fun _ => fin_onePlace fun _ => by
        try dsimp only
        split <;> first
          | exact .consume _ _ fun _ => fin_argsRow _ _ fun _ => .finish _ (exits_call _ _ _ _ _ _)
          | exact .read _ _ fun _ => fin_argsRow _ _ fun _ => .finish _ (exits_call _ _ _ _ _ _)
    | exact fin_leavesRow _ _ fun _ => by
        split <;> first
          | exact .finish _ (exits_none rfl)
          | exact .outside _
    | exact fin_leavesRow _ _ fun _ => .finish _ (exits_none rfl)
    | exact .write _ _ _ (.finish _ (exits_none rfl))
    | exact fin_resolveRow fun _ => fin_onePlace fun _ => .read _ _ fun _ => .finish _ (exits_none rfl)
    | exact fin_evRow (.finish _ (exits_none rfl))
    | exact fin_resolveRow fun _ => fin_onePlace fun _ => .read _ _ fun _ => by
        split <;> first
          | exact .finish _ (exits_none rfl)
          | exact .outside _
    | exact fin_handlesRow _ _ fun _ => by
        split <;> first
          | exact fin_writesRow _ _ (.finish _ (exits_none rfl))
          | exact .outside _

theorem exits_evsRow (L : Lowered) (c : Ctx T) (b : Body T) (fn : Nat) (act : ActId) (node : Node T)
    (rel : List (Place × (Owned → List ObjId))) (ends : List String) :
    ∀ (k : Nat) (st : AState T) (evs : List (Ev T)),
      RowFinishes (ExitsWith rel) (evsRow L c b fn act node rel ends k st evs)
  | _, _, [] => .finish _ (exits_none rfl)
  | i, st, [e] => exits_lastRow L c b fn act node st rel ends i e
  | i, st, e :: e' :: es => by
    have other := fin_evRow (c := c) (b := b) (act := act) (st := st) (k := i) (e := e)
      (exits_evsRow L c b fn act node rel ends (i + 1) (evStep c st e).1 (e' :: es))
    unfold evsRow
    split
    · refine (fin_decisionRow _ _ _).mono fun _ hc => ?_
      obtain ⟨_, rfl⟩ := hc
      exact exits_none rfl
    · exact fin_argsRow _ _ fun _ => .finish _ fun _ h => (Option.some.inj h).symm
    · exact other

/-- The machine releases of the locations a node releases. -/
def releasesAt (act : ActId) (rels : List (Loc T × T)) : List (Place × (Owned → List ObjId)) :=
  rels.filterMap fun (l, t) => (releasePlace act l).map fun q => (q, releaseWalk cells t)

theorem exits_nodeRow (L : Lowered) {fn j : Nat} (act : ActId) {b : Body T} {node : Node T} {a : AState T}
    (body : L.prog[fn]? = some b) (atNode : b.nodes[j]? = some node) (state : ((L.insOf fn b)[j]?).bind id = some a) :
    RowFinishes (ExitsWith (releasesAt act (nodeReleases (ctxAt cells (L.pr fn) b j) a node.evs).1))
      (nodeRow L fn j act) := by
  unfold nodeRow
  rw [body]
  dsimp only
  rw [state, atNode]
  exact exits_evsRow L _ _ fn act _ _ _ _ _ _

/-- Whether each released location is a place of the machine. -/
def placeable (rels : List (Loc T × T)) : Bool := rels.all fun (l, _) => (releasePlace ([], 0) l).isSome

theorem releasesAt_get {act : ActId} : ∀ {rels : List (Loc T × T)}, placeable rels = true →
    ∀ {k : Nat} {q : Place} {w : Owned → List ObjId}, (releasesAt act rels)[k]? = some (q, w) →
      ∃ l t, rels[k]? = some (l, t) ∧ w = releaseWalk cells t
  | [], _, k, _, _, h => by simp [releasesAt] at h
  | (l, t) :: rels, all, k, q, w, h => by
    obtain ⟨here, rest⟩ := Bool.and_eq_true_iff.mp (show ((releasePlace ([], 0) l).isSome && placeable rels) = true from all)
    obtain ⟨p, at_⟩ : ∃ p, releasePlace act l = some p := by
      unfold releasePlace at here ⊢
      split at here
      · cases steps : stepsPath _ with
        | some p => exact ⟨_, by simp; rfl⟩
        | none => simp [steps] at here
      · cases here
    have shape : releasesAt act ((l, t) :: rels) = (p, releaseWalk cells t) :: releasesAt act rels := by
      simp [releasesAt, at_]
    rw [shape] at h
    cases k with
    | zero =>
      cases h
      exact ⟨l, t, rfl, rfl⟩
    | succ k => exact releasesAt_get rest h

/-- The walks of an exit of the lowering with groups, as `Tests.walks` asks. -/
theorem walks (G : Grouped) (env : Env) (plain : G.low.patch = []) (agree : G.low.insAgree = true)
    (st : Strand GPt) (f : Frame GPt) (s store : Store) (evs : List RowEvent) (ctl : Control GPt)
    (rel : List (Place × (Owned → List ObjId))) (fn j : Nat) (b : Body T) (node : Node T) (a : AState T)
    (ran : execRow st.reach (Code.rowAt G f.point f.act) s [] = .ok store evs ctl) (carries : ctl.exitReleases = some rel)
    (at_ : G.layout f.point = some (fn, j)) (body : G.low.prog[fn]? = some b) (atNode : b.nodes[j]? = some node)
    (state : (G.run env).stateAt fn j = some a)
    (known : placeable (nodeReleases (ctxAt cells (G.low.pr fn) b j) a node.evs).1 = true)
    (_ : rel.length = (nodeReleases (ctxAt cells (G.low.pr fn) b j) a node.evs).1.length)
    (k : Nat) (q : Place) (w : Owned → List ObjId) (here : rel[k]? = some (q, w)) :
    ∃ l t, (nodeReleases (ctxAt cells (G.low.pr fn) b j) a node.evs).1[k]? = some (l, t) ∧ w = releaseWalk cells t := by
  have input : ((G.low.insOf fn b)[j]?).bind id = some a := by
    rw [insOf_eq G.low agree fn b body]
    simpa [Realized.stateAt, Realized.analysis, Grouped.run, body] using state
  have ofLow : ∀ (act : ActId) (entry next : Pt → GPt),
      execRow st.reach (InOrder.row (placed entry next) (G.low.rowAt (fn, j) act)) s [] = .ok store evs ctl →
      rel = releasesAt act (nodeReleases (ctxAt cells (G.low.pr fn) b j) a node.evs).1 := by
    intro act entry next went
    rw [InOrder.exec] at went
    cases low : execRow st.reach (G.low.rowAt (fn, j) act) s [] with
    | stuck why => rw [low] at went; cases went
    | ok store' evs' ctl' =>
      rw [low] at went
      cases went
      have finishes : RowFinishes (ExitsWith (releasesAt act (nodeReleases (ctxAt cells (G.low.pr fn) b j) a node.evs).1))
          (G.low.rowAt (fn, j) act) := by
        simpa [Lowered.rowAt, plain] using exits_nodeRow G.low act body atNode input
      exact own_execRow_finishes st.reach finishes low rel (by rw [← placed_exits entry next]; exact carries)
  have all : ∃ act, rel = releasesAt act (nodeReleases (ctxAt cells (G.low.pr fn) b j) a node.evs).1 := by
    obtain ⟨point, act, origin, _⟩ := f
    change execRow st.reach (G.rowAt point act) s [] = _ at ran
    cases point with
    | own p =>
      cases at_
      unfold Grouped.rowAt at ran
      dsimp only at ran
      split at ran
      · cases ran
        cases carries
      · exact ⟨_, ofLow _ _ _ ran⟩
    | member p starter =>
      cases at_
      exact ⟨_, ofLow _ _ _ ran⟩
    | done p starter => cases at_
  obtain ⟨act, rfl⟩ := all
  exact releasesAt_get known here

/-! ## The programs -/

/-- A lowered program with the analysis's states listed for the kernel. -/
abbrev States := List (Nat × List (Option (AState T)))

/-- `fn store(slot: &u64, value: u64) -> result: unit writes(slot)`. -/
def store : Body T :=
  { params := [("slot", "u64", .ref), ("value", "u64", .own)], row := [rowWrites "slot"], results := ["unit"]
    nodes := [
      nd [.assign (via "slot") (.leaf (bare (B "value"))), .scopeExit [["value"]]] [1],
      nd [retUnit] []] }

/-- `fn sink(box: Box<u64>) -> result: unit pure`, which releases it. -/
def sink : Body T :=
  { params := [("box", "Box<u64>", .own)], results := ["unit"]
    nodes := [nd [.scopeExit [["box"]]] [1], nd [retUnit] []] }

/-- A call of `store`, function `f`, of `place` with the value `n`. -/
def stores (f : Nat) (place : RPlace T) (n : Nat) : Ev T := .call f [.ref place, .own (lit (u n))] [place] [] false

/-- `sink(box: move b)` beside `store(slot: &y, value: 5)`, with a reference to
`x` formed before them and read after them. -/
def movesOwnerProgram : Lowered :=
  { prog := [
      { results := ["Status"]
        locals := [("b", "Box<u64>", .own), ("x", "u64", .own), ("y", "u64", .own), ("r", "u64", .ref), ("seen", "u64", .own)]
        nodes := [
          nd [.init "b" (.leaf (lit (boxed (u 7))))] [1],
          nd [.init "x" (.leaf (lit (u 1)))] [2],
          nd [.init "y" (.leaf (lit (u 2)))] [3],
          nd [.formRef "r" (B "x")] [4],
          nd [] [5],
          nd [.call 1 [.own (mv (B "b"))] [] [] false] [6],
          nd [stores 2 (B "y") 5] [7],
          nd [.init "seen" (.leaf (bare (via "r")))] [8],
          nd [.scopeExit [["b", "x", "y", "r", "seen"]]] [9],
          nd [retStatus 0] []] },
      sink, store] }

def movesOwnerStates : States :=
  lit% movesOwnerProgram.prog.zipIdx.map fun (b, i) => (i, (analyzeBody cells (movesOwnerProgram.pr i) b).pass.ins)

def movesOwner : Grouped :=
  { low := { movesOwnerProgram with ins := movesOwnerStates }, launches := [((0, 4), [(5, "b"), (6, "y")])] }

/-- `let sum = three(out: &v);`, whose body stores 3, 4 and 5 in `x`, `out` and
`y` by three members and returns `x`. -/
def insideCallProgram : Lowered :=
  { prog := [
      { results := ["Status"]
        locals := [("v", "u64", .own), ("sum", "u64", .own)]
        nodes := [
          nd [.init "v" (.leaf (lit (u 1)))] [1],
          nd [.call 1 [.ref (B "v")] [B "v"] ["sum"] false] [2],
          nd [.scopeExit [["v", "sum"]]] [3],
          nd [retStatus 0] []] },
      { params := [("out", "u64", .ref)], row := [rowWrites "out"], results := ["u64"]
        locals := [("x", "u64", .own), ("y", "u64", .own), ("sum", "u64", .own)]
        nodes := [
          nd [.init "x" (.leaf (lit (u 0)))] [1],
          nd [.init "y" (.leaf (lit (u 0)))] [2],
          nd [] [3],
          nd [stores 2 (B "x") 3] [4],
          nd [stores 2 (via "out") 4] [5],
          nd [stores 2 (B "y") 5] [6],
          nd [.init "sum" (.leaf (bare (B "x"))), .scopeExit [["x", "y"]]] [7],
          nd [.ret [.leaf (bare (B "sum"))] none] []] },
      store] }

def insideCallStates : States :=
  lit% insideCallProgram.prog.zipIdx.map fun (b, i) => (i, (analyzeBody cells (insideCallProgram.pr i) b).pass.ins)

def insideCall : Grouped :=
  { low := { insideCallProgram with ins := insideCallStates }
    launches := [((1, 2), [(3, "x"), (4, "out"), (5, "y")])] }

/-- The question whether index `i` is in the array, asked where the reference
is formed. -/
def inArray : Query T := .ltLen 1 (B "a")

/-- `let r = &a[i];`, then `store(slot: &x, value: 5)` beside
`store(slot: &y, value: 6)`, then a read of `r^`. -/
def keepsReferenceProgram : Lowered :=
  { prog := [
      { results := ["Status"], syms := [(1, "i")]
        locals := [("a", "Slots<u64>", .own), ("i", "u64", .own), ("x", "u64", .own), ("y", "u64", .own),
          ("r", "u64", .ref), ("seen", "u64", .own)]
        nodes := [
          nd [.init "a" (.leaf (lit (storage 2 2 0 [some (u 7), some (u 8)])))] [1],
          nd [.init "i" (.leaf (lit (u 1)))] [2],
          nd [.init "x" (.leaf (lit (u 0)))] [3],
          nd [.init "y" (.leaf (lit (u 0)))] [4],
          nd [.formRef "r" (at_ "a" [.index "Slots<u64>" 1])] [5],
          nd [] [6],
          nd [stores 1 (B "x") 5] [7],
          nd [stores 1 (B "y") 6] [8],
          nd [.init "seen" (.leaf (bare (via "r")))] [9],
          nd [.scopeExit [["a", "i", "x", "y", "r", "seen"]]] [10],
          nd [retStatus 0] []] },
      store]
    nodeFacts := [((0, 4), inArray)] }

def keepsReferenceStates : States :=
  lit% keepsReferenceProgram.prog.zipIdx.map fun (b, i) => (i, (analyzeBody cells (keepsReferenceProgram.pr i) b).pass.ins)

def keepsReference : Grouped :=
  { low := { keepsReferenceProgram with ins := keepsReferenceStates }, launches := [((0, 5), [(6, "x"), (7, "y")])] }

/-! ## Each run meets the relation and the premises -/

/-- What a program with no answer has in common. -/
theorem noAnswers {G : Grouped} (env : Env) (silent : ∀ fn j q, G.low.pr fn j q = false) :
    ProvesHolds G env cells G.low.pr G.layout (fun _ _ => Sym.own) := by
  intro _ _ _ _ _ fn j _ _ _ _ q yes
  rw [silent] at yes
  cases yes

theorem movesOwner_tests : Tests (movesOwner.run) Sym.own movesOwner.low.insOf placeable 60 where
  frozen := FrozenEvidence.of_walk (steps := 60) (by decide +kernel)
  valuation := rfl
  static := by decide +kernel
  entry := rfl
  received := .empty rfl (fun _ => rfl) (by decide +kernel) (by decide +kernel)
  cells := cells_lawful
  rebound := by decide +kernel
  states := insOf_eq movesOwner.low (by decide +kernel)
  tested := by decide +kernel
  separate := fun _ _ _ _ => rfl
  answers := noAnswers {} fun _ _ _ => rfl
  walks := walks movesOwner {} rfl (by decide +kernel)
  constants := by decide +kernel
  named := by decide +kernel
  readOnly := by decide +kernel
  results := by decide +kernel
  inputs := by decide +kernel
  owners := by decide +kernel
  waits := ⟨fun _ => false, by decide +kernel⟩
  literals := by decide +kernel

theorem insideCall_tests : Tests (insideCall.run) Sym.own insideCall.low.insOf placeable 60 where
  frozen := FrozenEvidence.of_walk (steps := 60) (by decide +kernel)
  valuation := rfl
  static := by decide +kernel
  entry := rfl
  received := .empty rfl (fun _ => rfl) (by decide +kernel) (by decide +kernel)
  cells := cells_lawful
  rebound := by decide +kernel
  states := insOf_eq insideCall.low (by decide +kernel)
  tested := by decide +kernel
  separate := fun _ _ _ _ => rfl
  answers := noAnswers {} fun _ _ _ => rfl
  walks := walks insideCall {} rfl (by decide +kernel)
  constants := by decide +kernel
  named := by decide +kernel
  readOnly := by decide +kernel
  results := by decide +kernel
  inputs := by decide +kernel
  owners := by decide +kernel
  waits := ⟨fun _ => false, by decide +kernel⟩
  literals := by decide +kernel

/-- The one answer the program's derivation gives. -/
theorem keepsReference_answer {fn j : Nat} {q : Query T} (yes : keepsReference.low.pr fn j q = true) :
    (fn, j) = (0, 4) ∧ q = inArray := by
  simpa [Lowered.pr, keepsReference, keepsReferenceProgram] using yes

/-- The index is in the array where the reference is formed. -/
theorem keepsReference_inArray :
    upTo keepsReference {} (fun m => running m fun _ f =>
      if keepsReference.layout f.point = some (0, 4) then inArray.holds cells Sym.own m.store f.readAct else true)
      60 (Machine.start keepsReference) = true := by
  decide +kernel

theorem keepsReference_answers : ProvesHolds keepsReference {} cells keepsReference.low.pr keepsReference.layout
    (fun _ _ => Sym.own) := by
  intro m none_ s st f fn j run at_ w same q yes
  obtain ⟨node, rfl⟩ := keepsReference_answer yes
  have here := running_at (upTo_reaches run.1 keepsReference_inArray (.refl _) none_) run
  rw [at_, node] at here
  simp only [↓reduceIte] at here
  have index : w (.at 1) = Sym.own (.at 1) := same _ rfl
  change (match lenOf cells Sym.own m.store f.readAct (B "a") with
    | some n => decide (Sym.own (.at 1) < n)
    | none => false) = true at here
  change (match lenOf cells Sym.own m.store f.readAct (B "a") with
    | some n => decide (w (.at 1) < n)
    | none => false) = true
  rw [index]
  exact here

theorem keepsReference_tests : Tests (keepsReference.run) Sym.own keepsReference.low.insOf placeable 60 where
  frozen := FrozenEvidence.of_walk (steps := 60) (by decide +kernel)
  valuation := rfl
  static := by decide +kernel
  entry := rfl
  received := .empty rfl (fun _ => rfl) (by decide +kernel) (by decide +kernel)
  cells := cells_lawful
  rebound := by decide +kernel
  states := insOf_eq keepsReference.low (by decide +kernel)
  tested := by decide +kernel
  separate := fun fn j p q => Bool.eq_false_iff.mpr fun yes => by
    have := (keepsReference_answer yes).2
    cases this
  answers := keepsReference_answers
  walks := walks keepsReference {} rfl (by decide +kernel)
  constants := by decide +kernel
  named := by decide +kernel
  readOnly := by decide +kernel
  results := by decide +kernel
  inputs := by decide +kernel
  owners := by decide +kernel
  waits := ⟨fun _ => false, by decide +kernel⟩
  literals := by decide +kernel

/-- Each realizes its program, and no strand of it is stuck for an ownership
reason. -/
theorem accepted :
    (RealizesProgram movesOwner {} cells movesOwner.low.pr movesOwner.low.prog movesOwner.layout (fun _ _ => Sym.own) ∧
      OwnershipStopsIn movesOwner {} NoneTaken) ∧
    (RealizesProgram insideCall {} cells insideCall.low.pr insideCall.low.prog insideCall.layout (fun _ _ => Sym.own) ∧
      OwnershipStopsIn insideCall {} NoneTaken) ∧
    (RealizesProgram keepsReference {} cells keepsReference.low.pr keepsReference.low.prog keepsReference.layout
        (fun _ _ => Sym.own) ∧ OwnershipStopsIn keepsReference {} NoneTaken) :=
  ⟨⟨movesOwner_tests.realizes, movesOwner_tests.stops⟩, ⟨insideCall_tests.realizes, insideCall_tests.stops⟩,
    ⟨keepsReference_tests.realizes, keepsReference_tests.stops⟩⟩

-- Exercise the exact local input of the safety composition on all rows,
-- including the launch, the move in the member and the empty return.
example (m : Machine GPt) (none : NoneTaken m) :
    SafetyAssembly.RowEvidence movesOwner {} cells movesOwner.low.pr movesOwner.low.prog
      movesOwner.layout (fun _ _ => Sym.own) m := by
  apply SafetyAssembly.rowEvidence_iff.mpr
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rows, _⟩ := accepted.1.1
  exact (rows m trivial).1 none

#check PrefixInduction.OrderedSites.race
-- The stage-one progress consumer gets waiting exclusion on the
-- supplied history without a whole-run premise or a successful next step.
example {R : Reader} {i : SafetyAssembly.Input R} {d : SafetyAssembly.Reading R}
    (basis : i.Basis d) (localSteps : i.Local d i.sourceStore) (covered : StepStaysCovered)
    (sites : PrefixInduction.OrderedSites i.code i.env (R.judges i.src) (i.view d) (i.Done d i.sourceStore))
    {m xs} (ex : Execution i.code i.env (m :: xs)) (clean : NoneTaken m) :
    i.Done d i.sourceStore m xs ∧ ¬ Race m.trace ∧ ∀ s, ¬ MemberWaits i.code m s := by
  obtain ⟨now, finished, waits⟩ := i.atHistory d basis localSteps covered sites ex clean
  exact ⟨now, finished.order.1, waits⟩

#print axioms SafetyAssembly.Input.atHistory
example {R : Reader} {i : SafetyAssembly.Input R} {d : SafetyAssembly.Reading R}
    {m xs} (done : i.Done d i.sourceStore m xs) :
    i.AnswersAt d (i.sourceStore m) m :=
  done.answersIn done.answers.changed

-- The launch-capable branch consumes this prefix, even if no step follows it.
example {R : Reader} {i : SafetyAssembly.Input R} {d : SafetyAssembly.Reading R}
    (inputs : i.OrderedInputs d) {ms n} (run : RunTo i.code i.env ms n)
    (limit : NoneTaken (ms n))
    (done : i.Done d i.sourceStore (ms n) (PrefixInduction.prior ms n)) :
    OrderedChecks i.code i.env (ms n) :=
  inputs.checks run limit done

-- A reading that marks ends as the code does, as ReadProgram.Parallel does,
-- meets the premise on member ends. One extra mark at a running frame fails it.
example {R : Reader} {i : SafetyAssembly.Input R} {d : SafetyAssembly.Reading R}
    (same : d.memberEnd = i.code.code.memberEnd) : i.EndsAreCodeEnds d := by
  intro m s st f name _ marked
  rw [← same]
  exact marked

example {R : Reader} {i : SafetyAssembly.Input R} {d : SafetyAssembly.Reading R}
    {m s st f name} (run : RunningFrame i.code i.env m s st f) (marked : d.memberEnd f.point = some name)
    (none : i.code.code.memberEnd f.point = none) : ¬ i.EndsAreCodeEnds d := by
  intro ends
  have found := ends m s st f name run marked
  rw [none] at found
  cases found

-- Chapter evidence preserves the node map of the supplied witness.
example {R : Reader} (i : SafetyAssembly.Input R) (w : Witness R)
    (h : ChapterPremises w i.src i.env i.start i.base.entry.2.formed)
    {m xs} (ex : Execution i.code i.env (m :: xs)) (limit : NoneTaken m) :
    OrderedOrigins w i.src i.env i.start i.base.entry.2.formed m :=
  h.ownership.origins m xs ex limit

#print axioms SafetyAssembly.OrderedLaunchParts.readTapes
#print axioms orderedOwnership
#print axioms SafetyAssembly.Input.OrderedInputs.checks
#print axioms SafetyAssembly.Input.Received.objects
#print axioms SafetyAssembly.Input.Received.realized
#print axioms SafetyAssembly.Input.Simulation.stands
#check SafetyAssembly.Input.SelectionAt
#print axioms SafetyAssembly.Input.Done.forMember
#check SafetyAssembly.Input.atMachine
#print axioms SafetyAssembly.Input.selectedReads
#check SafetyAssembly.Input.MemberTurn.kept
#check SafetyAssembly.Input.MemberTurn.answers
#check PrefixInduction.orderedHistory
#check PrefixInduction.fullHistory
-- The three conclusions for this input must follow without any
-- evidence about frozen contents on non-launching inputs.
example {R : Reader} {read : SafetyAssembly.Input R → SafetyAssembly.Reading R}
    (p : SafetyAssembly.Pieces R read) (i : SafetyAssembly.Input R) (launch : ¬ LaunchesNone i.code i.env) :
    R.NeverStuckAt i.src i.env i.start ∧ R.FactsHoldAt i.src i.env i.start ∧ R.RaceFreeAt i.src i.env i.start :=
  SafetyAssembly.safetyAt_launch p i launch

#print axioms SafetyAssembly.safetyAt_launch
#check SafetyAssembly.neverStuck
#check SafetyAssembly.factsHold
#check SafetyAssembly.raceFree
/-- info: 'Kernel.SafetyAssembly.neverStuck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SafetyAssembly.neverStuck
/-- info: 'Kernel.SafetyAssembly.factsHold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SafetyAssembly.factsHold
/-- info: 'Kernel.SafetyAssembly.raceFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SafetyAssembly.raceFree

/-! ## Chapter 7's conclusions at each member's entry -/

/-- What a test says at the machine where the member at node `j` is about to
run its call: the machine, its frame and the analysis's state. -/
def atMember (G : Grouped) (j : Nat) (test : Machine GPt → Strand GPt → Frame GPt → AState T → Bool) : Bool :=
  anyWithin G {} (fun m => match m.strand? [] with
    | some st => match st.pending, st.mode, st.frames with
      | [], .run, f :: _ => match f.point with
        | .member (fn, i) _ => i == j && (((G.run).stateAt fn i).any (test m st f))
        | _ => false
      | _, _, _ => false
    | none => false) 60 (Machine.start G)

/-- The entries of the members of all three programs. -/
def entries : List (Grouped × Nat) :=
  [(movesOwner, 5), (movesOwner, 6), (insideCall, 3), (insideCall, 4), (insideCall, 5), (keepsReference, 6),
    (keepsReference, 7)]

-- The launching activation's live bindings have values, and the places its
-- valid references name exist.
#guard entries.all fun (G, j) => atMember G j fun m _ f a =>
  liveHeld a m.store f.readAct && referencesExist a m.store f.readAct

-- Read in the member's own activation, neither holds.
#guard entries.all fun (G, j) => atMember G j fun m _ f a =>
  !liveHeld a m.store f.act && !referencesExist a m.store f.act

/-- A store with the value of one binding taken out. -/
def without (s : Store) (act : ActId) (x : String) : Store := (s.put (Place.binding act x) none).getD s

-- A live binding with no value fails the first, and a vanished target the second.
#guard entries.all fun (G, j) => atMember G j fun m _ f a =>
  a.live.all fun x => !liveHeld a (without m.store f.readAct x) f.readAct
#guard [6, 7].all fun j => atMember keepsReference j fun m _ f a =>
  !referencesExist a (without m.store f.readAct "a") f.readAct &&
    referencesExist a (without m.store f.readAct "x") f.readAct

/-- The accesses of a member's row, each changed by `g`. -/
def coveredWith (G : Grouped) (j : Nat) (reading : Frame GPt → ActId) (g : Access → Access) : Option Bool :=
  let test (want : Bool) := atMember G j fun m st f _ =>
    match execRow st.reach (Code.rowAt G f.point f.act) m.store [], f.point with
    | .ok _ evs _, .member (fn, _) _ =>
      (G.low.prog[fn]?).any fun b => writesCovered cells Sym.own b m.store (reading f) ((RowEvent.accesses evs).map g) == want
    | _, _ => false
  if test true then some true else if test false then some false else none

/-- An access moved to a binding of another activation. -/
def elsewhere (a : Access) : Access := { a with place := ⟨.binding ([], 9) "b", a.place.path⟩ }

-- The first member's move of the box is a write of the launching activation's
-- binding. It is outside the member's own activation, and no entry covers it.
#eval expectEq "the move, read in the launching activation" (coveredWith movesOwner 5 Frame.readAct id) (some true)
#eval expectEq "the move, read in the member's activation" (coveredWith movesOwner 5 Frame.act id) (some false)
#eval expectEq "a move of another activation's box" (coveredWith movesOwner 5 Frame.readAct elsewhere) (some false)

/-- `EffectCover` holds of the member that moves the box, by its theorem. -/
theorem move_covered {m : Machine GPt} {st : Strand GPt} {f : Frame GPt} {b : Body T}
    (run : OrderedFrame movesOwner {} m [] st f) (at_ : movesOwner.layout f.point = some (0, 5))
    (body : movesOwner.low.prog[0]? = some b) {after : Store} {evs : List RowEvent} {ctl : Control GPt}
    (ran : (movesOwner.run).result m st f = .ok after evs ctl) :
    ∀ a ∈ RowEvent.accesses evs, a.writes = true → OutsideActivation f.readAct a.place →
      ∃ e ∈ b.row, e.cat = .writes ∧ ∃ q ∈ (movesOwner.run).places m f e.path.place, q.covers a.place = true :=
  movesOwner_tests.covered run at_ body ran

/-! ## Chapter 9's write cover at a member -/

/-- Whether a root is a binding of activation `act`. -/
def bindingOf (act : ActId) : Root → Bool
  | .binding a _ => a == act
  | _ => false

/-- Whether a root is a binding of an activation other than `act`. -/
def bindingBeside (act : ActId) : Root → Bool
  | .binding a _ => a != act
  | _ => false

/-- Whether each write of a frame's row is of a binding of the activation the
frame is read in. -/
def writesOwn (m : Machine GPt) (st : Strand GPt) (f : Frame GPt) : Bool :=
  match execRow st.reach (Code.rowAt movesOwner f.point f.act) m.store [] with
  | .ok _ evs _ => (RowEvent.accesses evs).all fun a => !a.writes || bindingOf f.readAct a.place.root
  | .stuck _ => true

theorem covered_of_own {m : Machine GPt} (own : running m (writesOwn m) = true) (prog : Prog T Unit)
    (r : Realization T GPt) : RowKindCoveredAt true movesOwner {} prog r m := by
  intro s st f fn i g b store evs ctl run _ _ _ ran n a now at_ _ kind passed
  have all := running_at own run
  unfold writesOwn at all
  rw [ran] at all
  have here : (!a.writes || bindingOf f.readAct a.place.root) = true :=
    List.all_eq_true.mp all a (List.mem_of_getElem? at_)
  rcases passed with ⟨x, name, root, other⟩ | ⟨o, root, _⟩
  · rw [kind, root] at here
    exact absurd (eq_of_beq (show (x == f.readAct) = true from here)) other
  · rw [kind, root] at here
    exact nomatch (show false = true from here)

/-- A view that places every point at the one node of a body that names no
path. -/
def bare : Fn T Unit where
  name := "main"
  boundary := ⟨[], [], [], false, [], [], false, false⟩
  body := some { nodes := [.other], statements := [0], entry := 0, normalExit := 1, returnSink := 1, vertices := 2
                 succ := fun _ => [1], contributes := fun _ => [] }

def bareProg : Prog T Unit := [bare]

def bareView : Realization T GPt where
  site _ := some ("main", 0)
  entry _ := none
  states _ _ := { tc := cells, pr := fun _ => false, resolve := fun _ => none, opened := [] }
  val _ _ := Sym.own
  variantOf _ _ := none
  okTag := 0
  errTag := 1

/-- The root's running frame. -/
def frameAt (m : Machine GPt) : Option (Strand GPt × Frame GPt) :=
  match m.ended, m.strand? [] with
  | none, some st =>
    match st.pending, st.mode, st.frames with
    | [], .run, f :: _ => some (st, f)
    | _, _, _ => none
  | _, _ => none

theorem frameAt_running {m : Machine GPt} {st : Strand GPt} {f : Frame GPt}
    (reach : Reaches movesOwner {} (Machine.start movesOwner) m) (h : frameAt m = some (st, f)) :
    RunningFrame movesOwner {} m [] st f := by
  unfold frameAt at h
  split at h
  · rename_i live strand
    split at h
    · rename_i pending mode frames
      cases h
      exact ⟨reach, live, strand, pending, mode, _, frames⟩
    · cases h
  · cases h

/-- Whether the `n`th access is a write of a binding outside the frame's own
activation. -/
def writesBeside (m : Machine GPt) (st : Strand GPt) (f : Frame GPt) (evs : List RowEvent) (n : Nat) : Bool :=
  match (RowEvent.accesses evs)[n]?, rowStoreBefore movesOwner m st f n with
  | some a, some _ => a.writes && bindingBeside f.act a.place.root
  | _, _ => false

/-- Whether the frame is at the first member's entry and moves the box there. -/
def movesBox (m : Machine GPt) (st : Strand GPt) (f : Frame GPt) : Bool :=
  f.point == .member (0, 5) ([], 0) &&
    match execRow st.reach (Code.rowAt movesOwner f.point f.act) m.store [] with
    | .ok _ evs _ => (List.range (RowEvent.accesses evs).length).any (writesBeside m st f evs)
    | .stuck _ => false

/-- Where the first member moves the box, chapter 9's write cover holds under
every view: the write is of a binding of the activation the member is read in,
which no row speaks of. Read in the member's own activation, the same write is
outside it, and a view whose bodies name no path does not cover it. -/
theorem member_cover : ∃ (m : Machine GPt) (st : Strand GPt) (f : Frame GPt), RunningFrame movesOwner {} m [] st f ∧
    f.point = .member (0, 5) ([], 0) ∧
    (∀ (prog : Prog T Unit) (r : Realization T GPt), RowKindCoveredAt true movesOwner {} prog r m) ∧
    ¬ (letI : PointReading GPt := .own GPt; RowKindCoveredAt true movesOwner {} bareProg bareView m) := by
  have found : anyWithin movesOwner {} (fun m => running m (writesOwn m) &&
      (frameAt m).any fun x => movesBox m x.1 x.2) 60 (Machine.start movesOwner) = true := by decide +kernel
  obtain ⟨m, reach, both⟩ := anyWithin_reaches found
  obtain ⟨own, moved⟩ := Bool.and_eq_true_iff.mp both
  cases at_ : frameAt m with
  | none =>
    rw [at_] at moved
    exact nomatch (show false = true from moved)
  | some x =>
    obtain ⟨st, f⟩ := x
    rw [at_] at moved
    have run := frameAt_running reach at_
    obtain ⟨point, moved⟩ := Bool.and_eq_true_iff.mp (show movesBox m st f = true from moved)
    refine ⟨m, st, f, run, eq_of_beq point, covered_of_own own, fun cover => ?_⟩
    split at moved
    · rename_i store evs ctl ran
      obtain ⟨n, _, here⟩ := List.any_eq_true.mp moved
      unfold writesBeside at here
      split at here
      · rename_i a now access before
        obtain ⟨writes, beside⟩ := Bool.and_eq_true_iff.mp here
        have outside : OutsideActivation f.act a.place := by
          unfold bindingBeside at beside
          split at beside
          · rename_i other name root
            exact ⟨other, name, root, by simpa using beside⟩
          · cases beside
        obtain ⟨e, mem, _⟩ := cover [] st f "main" 0 bare _ store evs ctl run rfl rfl rfl ran n a now access before writes
          (.inl outside)
        cases (show e ∈ ([] : List PathAccess) from mem)
      · cases here
    · cases moved

/-! ## The captured index -/

/-- The run with the captured index read as 0 at a member's end. -/
def changedAtEnd : Realized Grouped GPt T :=
  { keepsReference.run with val := fun _ f => match f.point with
      | .done _ _ => fun _ => 0
      | _ => Sym.own }

/-- The valuation that keeps the index across the group carries the captured
symbols; one that changes it at a member's end does not. -/
theorem captured :
    CapturesKept keepsReference {} cells keepsReference.low.pr keepsReference.low.prog keepsReference.layout
        (fun _ _ => Sym.own) ∧
      ¬ CapturesKept changedAtEnd.code changedAtEnd.env changedAtEnd.tc changedAtEnd.pr changedAtEnd.prog
        changedAtEnd.nodeOf changedAtEnd.val := by
  refine ⟨capturesKept_const (by decide +kernel), ?_⟩
  have found : anyWithin keepsReference {} (changesCapture changedAtEnd) 60 (Machine.start keepsReference) = true := by
    decide +kernel
  obtain ⟨m, reach, changed⟩ := anyWithin_reaches found
  exact changes_captures reach changed

-- With the kept valuation no step changes the index.
#guard !anyWithin keepsReference {} (changesCapture keepsReference.run) 60 (Machine.start keepsReference)

end Probe.MembersRealize
