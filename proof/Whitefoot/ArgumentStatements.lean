module

public import Whitefoot.SiblingStatements
public import Whitefoot.Concurrency
public import Whitefoot.ViewsAgree

/-!
# Argument paths still select what was passed [EFF-5, REF-1]

`ArgumentsStillSelect` states what `RowApartSound` takes of the paths a call
passed (`ArgumentsStillSelectAt`): while the activation is in use, they select
in the present store what they selected at the call. In an execution that
overlapped members it says so of the parameters the callee's row names. The
caller judged the paths against what the callee may write [EFF-5], and a
started activation's arguments stay lent until its join [WAIT-3].

A path's selection reads the descriptors of the storages it steps through
(`Realization.ArgumentStorage`), and an operation that takes elements from a
window writes its `len` alone of them. So `StorageChangesNamedAt` asks of each
step that a storage it does not keep (`Store.KeepsStorage`) is one a write
shown at a node names, the window's last elements among what may name it
(`OverlapAt.NamesStorage`): a row that only writes `len` is judged beside
`a[3]` as one that keeps the elements [WIN-2]. `ReferencesKept` and
`PassedStatesHeldAt` say what a frame's references are while it lives, and
the premises on the runs of an execution (`PermittedChoice`, `RunsRead`) say of
the members of an overlapped run what no row says: where they may overlap, the
judgment of the run keeps their accesses apart (`SiblingsKeepArguments`).
-/

@[expose] public section


namespace Kernel

attribute [local instance] PointReading.own
set_option allowUnsafeReducibility true
attribute [local reducible] Frame.readAct

variable {T K C P : Type}

/-- Whether a step reads the storage it steps from: a handle, a descriptor,
the slot map, or whether a map is there (`selStep`, `Sel.stepBound`, `Sel.stepShaped`).
A field, a payload and a measure step of one place reads none. -/
def StepR.readsStorage : StepR T → Bool
  | .content => true
  | .index .. | .segment .. | .range .. | .segAll _ | .page .. | .part .. | .key _ | .keys _ => true
  | _ => false

/-- A step through a stored handle must still select the same object. -/
def Store.keepsHandle (st st' : Store) (w : Place) : Bool :=
  match st.get? w with
  | some (.owned (.handle o)) =>
    match st'.get? w with
    | some (.owned (.handle o')) => o == o'
    | _ => false
  | _ => true

theorem Store.keepsHandle_of {st st' : Store} {w : Place} (h : st.keepsHandle st' w = true)
    {o : ObjId} (here : st.get? w = some (.owned (.handle o))) :
    st'.get? w = some (.owned (.handle o)) := by
  simp only [Store.keepsHandle, here] at h
  split at h
  · rename_i o' eq
    rw [eq, beq_iff_eq.mp h]
  · cases h

/-- The storage at `w` in a store and in a later one selects alike: its
`head` and `cap` stay, its `len` does not fall and stays within the capacity
where it was, a value with parts stays one, each segment keeps its extent
and a handle still names the same object.
Every subscript, range and page formed within the bounds before selects what
it did, a page the elements placed since as well. -/
def Store.KeepsStorage (tc : TypeCells T) (st st' : Store) (w : Place) : Prop :=
  (∀ n h c, descriptor st w = some (n, h, c) →
    ∃ n', descriptor st' w = some (n', h, c) ∧ n ≤ n' ∧ (n ≤ c → n' ≤ c)) ∧
  (∀ k t ps, st.get? w = some (.owned (.agg k t ps)) → ∃ k' t' ps', st'.get? w = some (.owned (.agg k' t' ps'))) ∧
  (∀ t i v v', st.get? w = some (.owned v) → st'.get? w = some (.owned v') →
    tc.segmentExtent t v' i = tc.segmentExtent t v i) ∧
  ∀ o, st.get? w = some (.owned (.handle o)) → st'.get? w = some (.owned (.handle o))

/-- Path `a`, read at a node with the given values and references in a store,
reaches the storage at `w`: within its bounds and shapes it selects `w` or a
place `w` lies in (`Sel.holds`), or it is the last or the filled part of the window at `w`,
which every removal from the window's end writes [WIN-2, OP-10]. -/
def OverlapAt.ReachesStorage [DecidableEq T] (o : OverlapAt T) (val : Valuation) (st : Store) (act : ActId)
    (targets : Nat × String → Option Sel) (a : CodePath) (w : Place) : Prop :=
  ∃ l u, l.heldAt o.tc val st act targets = true ∧ l.targetHeld o.tc val st act targets = true ∧
    l.select o.tc val st act targets = some u ∧
    ((o.resolve a = some l ∧ u.holds w = true) ∨
      ∃ t p, p.holdsLast = true ∧ o.resolve a = some (l.extend [.part t p]) ∧ u = .one w)

/-- Path `a` names the storage at `w`: it reaches it
(`OverlapAt.ReachesStorage`), and the state of an object it starts at is one
an atomic statement of the function opened there. -/
def OverlapAt.NamesStorage [DecidableEq T] (o : OverlapAt T) (val : Valuation) (st : Store) (act : ActId)
    (targets : Nat × String → Option Sel) (a : CodePath) (w : Place) : Prop :=
  (∀ s, a.root = .state s → o.openedNames.contains s = true) ∧ o.ReachesStorage val st act targets a w

/-- Some write that node `i` of function `fn` contributes, that of the
operation, the host function or the function it calls included
(`nodeContributes`), names the storage at `w` for frame `fr` of machine `m`,
in the store `now` with the frame's references as they are at `m`. -/
def Realization.WriteNames [FrameNaming P] [DecidableEq T] (r : Realization T P) (prog : Prog T K) (m : Machine P) (fr : Frame P)
    (now : Store) (w : Place) : Prop :=
  ∃ fn i f b, AtNode prog r fr.point fn i f b ∧ i < b.nodes.length ∧ ∃ x ∈ nodeContributes prog b i, x.write = true ∧
    (r.states fn i).NamesStorage (r.val m fr) (fr.recalled m.store now) fr.act (fr.seenTargets (r.targets m fr)) x.path
      (w.renamed fr.rooted)

/-- Path `a`, read with the values, the references and the store `before` that
its frame of activation `act` had, stands in the store `now` and has a step
that reads the storage at `w` (`StepR.readsStorage`). -/
def OverlapAt.StepsThrough [DecidableEq T] (o : OverlapAt T) (val : Valuation) (before now : Store) (act : ActId)
    (targets : Nat × String → Option Sel) (a : CodePath) (w : Place) : Prop :=
  ∃ (l l' : Loc T) (step : StepR T) (ts : List (StepR T)), o.resolve a = some l ∧
    l.heldAt o.tc val (before.recall now act) act targets = true ∧
    l.targetHeld o.tc val (before.recall now act) act targets = true ∧
    ((l'.extend [step]).extend ts = l ∨ (l'.extend [step]).extend ts = .path l.known) ∧ step.readsStorage = true ∧
    l'.select o.tc val (before.recall now act) act targets = some (.one w)

/-- The storage at `w` is one that the path of a reference argument passed to
activation `act` steps through at turn `p` (`OverlapAt.StepsThrough`): some
path of the argument's set, where a call node began the activation, or where it
is the entry's, which the call `e` began as the execution started
(`EntryCallMade`). -/
def Realization.ArgumentStorage [FrameNaming P] [DecidableEq T] [Code C P] (r : Realization T P) (c : C) (env : Env)
    (prog : Prog T K) (e : EntryCall T) (ms : Nat → Machine P) (p : Nat) (act : ActId) (w : Place) : Prop :=
  (∃ (j : Nat) (s : StrandId) (st : Strand P) (g : Frame P) (gn : String) (k : Nat) (gf : Fn T K) (gb : BodyView T)
    (site : CallSite) (paths : List CodePath) (a : CodePath),
    j < p ∧ BeginsAt c env (ms j) s st g (ms (j + 1)) act ∧ AtNode prog r g.point gn k gf gb ∧
    (gb.node k).callSite? = some site ∧ .ref paths ∈ site.args ∧ a ∈ paths ∧
    (r.states gn k).StepsThrough (r.val (ms j) g) (g.view (ms j).store) (g.view (ms p).store) g.act
      (g.seenTargets (r.targets (ms j) g)) a (w.renamed g.rooted)) ∨
  act = (startFrame (P := P) c).act ∧ ∃ (paths : List CodePath) (a : CodePath), .ref paths ∈ e.site.args ∧ a ∈ paths ∧
    e.state.StepsThrough e.val (Machine.start c : Machine P).store (ms p).store e.act (fun _ => none) a w

/-- Path `a`, read with the values and the references its frame of activation
`act` had, still stands in the store `new`, and selects there what it selected
in the store `old` or what that begins, where what it selected there is in a
frozen object's value. Each store reads the frame's references as they were. -/
def OverlapAt.KeepsFrozen [DecidableEq T] (o : OverlapAt T) (val : Valuation) (old new : Store) (act : ActId)
    (targets : Nat × String → Option Sel) (a : CodePath) : Prop :=
  ∀ l u, o.resolve a = some l → l.heldAt o.tc val old act targets = true →
    l.targetHeld o.tc val old act targets = true → l.select o.tc val old act targets = some u → u.inFrozen = true →
    l.heldAt o.tc val new act targets = true ∧ l.targetHeld o.tc val new act targets = true ∧
      ∃ u', l.select o.tc val new act targets = some u' ∧ u.IsPrefix u'

/-- The step after turn `p` keeps what each argument in use selects in a frozen
object's value (`OverlapAt.KeepsFrozen`), for the paths of a call and for those
of the call that starts the execution. What such a path selects lies in no
storage it steps through before the handle it crosses, so
`StorageChangesNamedAt` cannot be refuted from what the callee's row says of the
referent alone. #2121 proves this from the caller's comparison with the
prefixes the path resolves through, and removes it as a premise. -/
def FrozenArgumentsKeptAt [FrameNaming P] [DecidableEq T] [Code C P] (c : C) (env : Env) (prog : Prog T K)
    (r : Realization T P) (e : EntryCall T) (ms : Nat → Machine P) (p : Nat) : Prop :=
  (∀ act, InUse c env ms (p + 1) act → ∀ (j : Nat) (s : StrandId) (st : Strand P) (g : Frame P) (gn : String) (k : Nat)
    (gf : Fn T K) (gb : BodyView T) (site : CallSite) (paths : List CodePath) (a : CodePath),
    j < p → BeginsAt c env (ms j) s st g (ms (j + 1)) act → AtNode prog r g.point gn k gf gb →
    (gb.node k).callSite? = some site → .ref paths ∈ site.args → a ∈ paths →
    (r.states gn k).KeepsFrozen (r.val (ms j) g) (g.recalled (ms j).store (ms p).store)
      (g.recalled (ms j).store (ms (p + 1)).store) g.act (g.seenTargets (r.targets (ms j) g)) a) ∧
  (InUse c env ms (p + 1) (startFrame (P := P) c).act → ∀ (paths : List CodePath) (a : CodePath),
    .ref paths ∈ e.site.args → a ∈ paths →
    e.state.KeepsFrozen e.val ((Machine.start c : Machine P).store.recall (ms p).store e.act)
      ((Machine.start c : Machine P).store.recall (ms (p + 1)).store e.act) e.act (fun _ => none) a)

/-- Owed by the reading of a program (#2170), the operations' rows (#2094) and
part L4's paths that stand: where the step after turn `p` does not keep a
storage that an argument's path steps through (`Realization.ArgumentStorage`)
of an activation still in use after it, the step is one of a strand that owes
no release. The storage lies in a binding, or in the state of an object that
the strand reaches under an atomic statement [SHARE-2, SHARE-3], since an
immutable root admits reads only [EXEC-2], and one of these holds.

- The storage lies in a binding of the activation at the strand's head, or a
  write shown at the node that activation last ran names it
  (`Realization.WriteNames`), as its frame ran the node: at this turn, or at an
  earlier one, where the strand has waited since for a host's outcome, which
  the host produces, or for a join. The frame that waits for a host already
  stands at the point it goes on at, so its point does not say which node made
  the call.
- The frame runs code of a definition the build supplies, which is at no node,
  and a write shown at the call on the same strand that began its activation
  names it [PRE-1]. A start passes only values [WAIT-3], so code it runs
  writes no storage of another activation.
- The frame returns, and a write shown at the node where the activation below
  it made a call names it: an update's target is one [OP-12].

A release ends only what no argument in use names [STOR-3, FN-10]. The last
part, `FrozenArgumentsKeptAt`, is what #2121 still owes of arguments in frozen
values. -/
def StorageChangesNamedAt [FrameNaming P] [DecidableEq T] [Code C P] (c : C) (env : Env) (prog : Prog T K) (r : Realization T P)
    (e : EntryCall T) (ms : Nat → Machine P) (p : Nat) : Prop :=
  (∀ (act : ActId) (w : Place), InUse c env ms (p + 1) act → r.ArgumentStorage c env prog e ms p act w →
    (∀ fn i, Store.KeepsStorage (r.states fn i).tc (ms p).store (ms (p + 1)).store w) ∨
    ∃ (src : StepSource) (s : StrandId) (st : Strand P) (fr : Frame P) (rest : List (Frame P)),
      stepAt c env (ms p) src = some (ms (p + 1)) ∧ (src = .strand s ∨ src = .host s) ∧
      (ms p).strand? s = some st ∧ st.pending = [] ∧ st.frames = fr :: rest ∧
      ((∃ d x, w.root = .binding d x) ∨ ∃ o, w.root = .state o ∧ o ∈ st.reach.holding) ∧
      ((∃ x, w.root = .binding fr.act x) ∨
        (∃ (q : Nat) (st₀ : Strand P) (g : Frame P), q ≤ p ∧ RunningFrame c env (ms q) s st₀ g ∧
          g.act = fr.act ∧ (∀ q' z h, q < q' → q' ≤ p → RunningFrame c env (ms q') s z h → h.act ≠ fr.act) ∧
          r.WriteNames prog (ms q) g (ms p).store w) ∨
        ∃ (j : Nat) (st₀ : Strand P) (g : Frame P) (next : ActId),
          j < p ∧ BeginsAt c env (ms j) s st₀ g (ms (j + 1)) next ∧
          ((next = fr.act ∧ ∃ fn, r.supplied fr.point = some fn) ∨
            ∃ below rest', rest = below :: rest' ∧ below.act = g.act ∧
              ∃ st', (ms (p + 1)).strand? s = some st' ∧ st'.frames = rest) ∧
          r.WriteNames prog (ms j) g (ms p).store w)) ∧
  FrozenArgumentsKeptAt c env prog r e ms p

/-- Whether an activation has a frame at a machine. -/
def Machine.hasFrame (m : Machine P) (act : ActId) : Prop := ∃ y ∈ m.strands, ∃ h ∈ y.frames, h.act = act

/-- Whether a frame of a machine reads what its function was passed from
activation `act` (`Frame.savedAct`). Where no code is a member's, that is
whether the activation has a frame (`Machine.hasFrame`). -/
def Machine.hasSaved [FrameNaming P] (m : Machine P) (act : ActId) : Prop :=
  ∃ y ∈ m.strands, ∃ h ∈ y.frames, h.savedAct = act

/-- Owed by part L4's frame invariant (#814) and the reading of a program
(#2170): what the references of an execution's activations are up to its turn
`p` [REF-1].

- `entries`: while a frame reads what its function was passed from an
  activation, each binding that keeps what a reference parameter was passed on
  entry holds what it held.
- `referents`: what a parameter refers to lies in no root that ever holds a
  reference, since a reference names a value, and a variable that holds one is
  replaced by the path it names.
- `members`: a member of an overlapped run has its starter's referents
  [WAIT-2], each read from the activation that keeps them for the frame. -/
structure ReferencesKept [FrameNaming P] [Code C P] (c : C) (env : Env) (prog : Prog T K) (r : Realization T P)
    (ms : Nat → Machine P) (p : Nat) : Prop where
  entries : ∀ q q' act x, q ≤ q' → q' ≤ p → (ms q).hasSaved act → (ms q').hasSaved act →
    (ms q').store.root? (.binding act (entryName x)) = (ms q).store.root? (.binding act (entryName x))
  referents : ∀ q q' act x u, q ≤ p → q' ≤ p → (ms q).hasSaved act →
    rootSel (ms q).store act (.refParam x) = some u → u.RootsIn fun R => (ms q').store.holdsReference R = false
  members : ∀ j s st g act gn k gf gb a x u, BeginsAt c env (ms j) s st g (ms (j + 1)) act → j < p →
    AtNode prog r g.point gn k gf gb → (gb.node k).callSite? = none →
    (∃ y ∈ (ms (j + 1)).strands, ∃ h ∈ y.frames, h.act = act ∧ h.savedAct = a) →
    rootSel (ms (j + 1)).store a (.refParam x) = some u → rootSel (ms j).store g.savedAct (.refParam x) = some u

/-- `ReferencesKept.members` where each frame reads its own activation. -/
theorem ReferencesKept.launched [Code C P] {c : C} {env : Env} {prog : Prog T K} {r : Realization T P}
    {ms : Nat → Machine P} {p : Nat} (h : ReferencesKept c env prog r ms p) {j : Nat} {s : StrandId} {st : Strand P}
    {g : Frame P} {act : ActId} {gn : String} {k : Nat} {gf : Fn T K} {gb : BodyView T} {x : String} {u : Sel}
    (begins : BeginsAt c env (ms j) s st g (ms (j + 1)) act) (lt : j < p) (at₀ : AtNode prog r g.point gn k gf gb)
    (node : (gb.node k).callSite? = none) (hu : rootSel (ms (j + 1)).store act (.refParam x) = some u) :
    rootSel (ms j).store g.act (.refParam x) = some u := by
  obtain ⟨y, hy, f, hf, same⟩ := begins.begun
  exact h.members j s st g act gn k gf gb act x u begins lt at₀ node ⟨y, hy, f, hf, same, same⟩ hu

/-- Owed by #1225 with `ParametersMissOpenedStatesAt`, from the reading of a
body (#2170) and part L4 [SHARE-2, SHARE-3, WAIT-1]: a state that a reference
parameter of an activation refers to is one an atomic statement below the
activation holds, and it holds it while the activation is in use. So at turn
`p`, each strand of the activation's context that has a frame begun from the
activation reaches the state under that statement, and no atomic statement of
such a frame opens the state again, since a statement holds none in
another. -/
def PassedStatesHeldAt [FrameNaming P] [Code C P] (c : C) (env : Env) (r : Realization T P) (ms : Nat → Machine P) (p : Nat) :
    Prop :=
  ∀ q act x u, q ≤ p → (ms q).hasFrame act → rootSel (ms q).store act (.refParam x) = some u →
    ∀ y ∈ (ms p).strands, ∀ h ∈ y.frames, BegunFrom c env ms p act h.act →
      ((∀ z, z ≠ [] → IsContext (ms p) z → z <+: y.id → z <+: act.1) →
        u.RootsIn fun R => ∀ o, R = .state o → o ∈ y.reach.holding) ∧
      ∀ s fn i a v, RunningFrame c env (ms p) s y h → r.site h.point = some (fn, i) →
        (r.states fn i).openedNames.contains a = true → rootSel (h.view (ms p).store) h.act (.state a) = some v →
        u.RootsIn fun R => v.RootsIn fun R' => R ≠ R'

/-- A step under one taken member of a run, however deep, keeps the paths passed
for each activation in use under another member of it (`ActivationPathsKept`),
at every turn of the execution before turn `p` [PAR-1, PAR-2]. The members'
accesses are disjoint where they may overlap, and no row of either says so. Two
members were taken, so it speaks of the parameters the rows name (`ParamKept`):
PAR-1 leaves a read of a contract out of what it compares.
`CallProof.siblingsKeepArguments` proves it from the premises of
`ArgumentsStillSelect`. -/
def SiblingsKeepArguments [FrameNaming P] [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] (c : C) (env : Env) (prog : Prog T K)
    (r : Realization T P) (ms : Nat → Machine P) (p : Nat) : Prop :=
  ∀ (q : Nat) (src : StepSource) (y z : StrandId) (key key' : MemberKey) (act : ActId),
    q < p → stepAt c env (ms q) src = some (ms (q + 1)) →
    (y, key) ∈ (ms (q + 1)).members → (z, key') ∈ (ms (q + 1)).members → key.taken = true → key'.taken = true →
    key.origin = key'.origin → key.site = key'.site → y ≠ z → y <+: src.concerns → z <+: act.1 →
    InUse c env ms (q + 1) act → ActivationPathsKept c env prog r ms q act →
    ActivationPathsKept c env prog r ms (q + 1) act

/-- In an execution of code that realizes an accepted program, the paths passed
for an activation's reference arguments select, while the activation is in use
at turn `p`, what they selected when it began (`ArgumentsStillSelectAt`), those
of the call that starts the execution among them. It says this of every
parameter where no parallel group's permission was taken, and of those the
callee's row names otherwise (`ParamKept`). Nothing the activation or one
beside it writes takes the storage they name away or moves it. A callee writes
only under the paths its row substitutes, which the call proved apart from the
other arguments; a started activation was passed values alone [WAIT-3], so its
starter may write what it goes on with; the members of an overlapped run keep
what another's row names (`SiblingsKeepArguments`); a row names only places its
frame may name; and a window whose elements move or leave has a write that
names them. `CallProof.argumentsStillSelect` proves it, and `CallProof.Given.next`
is one step of the execution.

The premises are chapter 9's, those of `RowApartSound` among them, and speak of
the machines up to turn `p` of the execution `ms`. Of the states' answers it
takes, at each call, the truth of those that separate the call's arguments
(`CallsJudgedTrulyAt`). Of the runs whose permission the execution took it
takes that the judges `J` permit them by the views of `R`, and what those views
say (`RunsRead`). Of chapter 7's judgments it takes two facts, that the
paths stand as the call begins (`PassedPathsStandAt`) and that the references
each frame holds are well formed (`FramesHoldReferencesAt`), and not that
chapter 7 accepts the calls: its rows end before a window part, so it holds
`a[3]` and the append slot of `a` to overlap, and a call that passes `&a[3]`
and `&a` to a callee that appends to the second is one this statement speaks
of. -/
def ArgumentsStillSelect : Prop :=
  ∀ (T K C P Q : Type) [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P]
    (prog : Prog T K) (c : C) (r : Realization T P) (env : Env) (e : EntryCall T) (J : Judges Q)
    (R : RunReading P Q T) (ms : Nat → Machine P) (p : Nat),
    Accepted prog r.states → RealizesCalls c env prog r → ControlCellsStructural c prog r →
    MembersRealized c prog r → SuppliedCodeConfined c prog r → ConstArgsUnwritten prog →
    PathsResolveByStep prog r → (∀ fn i, LawfulCells (r.states fn i).tc) →
    (∀ f ∈ prog, f.boundary.NamesNoSummary) → StartArgsAreValues (P := P) c →
    EntryCallMade c prog r e → RunTo c env ms p → RowsStayLocalIn c env (ms p) → ReferencesKept c env prog r ms p →
    PermittedChoice J (viewsAt c R.views (ms p)) env → RunsRead c env prog r J R ms p →
    PassedPathsStandAt c env prog r (ms p) →
    (∀ q, q ≤ p → PassedStatesHeldAt c env r ms q) → (∀ q, q < p → StorageChangesNamedAt c env prog r e ms q) →
    (∀ q, q ≤ p → FramesHoldReferencesAt (ms q)) →
    (∀ n, Reaches c env n (ms p) →
      CoverPositionsKeptAt c env prog r n ∧ ParametersMissOpenedStatesAt c env prog r n ∧
        OpenedStatesApartAt c env r n) →
    (∀ n src n', stepAt c env n src = some n' → Reaches c env n' (ms p) → CallsJudgedTrulyAt c env prog r n) →
    ArgumentsStillSelectAt c env prog r e ms p

end Kernel
