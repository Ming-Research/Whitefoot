import Whitefoot.TypingStatements
import Whitefoot.OwnProofs.Interface

/-!
# What a read of one event gives (part L4)

`TypedRowsEnd` speaks of rows whose reads give what the walk takes them to.
That they do is stated here for one event at a time (`EventReadsTyped`,
#1925): each read an event makes gives a value of the kind chapter 7's view
gives its place (`accessKind`), and so does each read of the guard of the
atomic statement a node begins.

Its conditions are of one frame's data (`RowSite`): what the program's tables
judge of its bodies (`BodiesJudged`), what the store holds as the row starts
(`RowSite.Entered`, `RowSite.Judged`), what it holds before the event
(`BoundaryFacts`), and the accesses the event has made since (`EventMoves`).
None speaks of a run or says that code realizes the bodies, so whoever proves
that it does can use the statement of the steps already made (#1225, #1967).
`OwnProofs/ReadsTyped.lean` proves that a realized run gives them all, so
that each read of a reached row is typed (`readsTyped_of`), and that at the
start of a row the frame invariant, the open state's type, separation from
parameter targets and the declared references' kinds give the facts before
the first event (`boundaryFacts_start`).

A transfer's reads are no part of the statement: each takes the temporary a
self-tail call left. `OwnProofs/ReadsTyped.lean` types them from the frame
invariant and the kinds of the temporaries at the start of the row.
-/

namespace Kernel

section
variable {P T : Type} [DecidableEq T]

/-- What chapter 7's tables judge of a program's bodies, as `RealizesProgram`
asks it, with the two forms of its transfers and places. Each is of the
bodies, their answers and the cells alone. -/
structure BodiesJudged (tc : TypeCells T) (pr : Nat → Nat → Query T → Bool) (prog : OwnProgram T) : Prop where
  accepted : accepted tc pr prog = true
  formed : programFormed tc pr prog = true
  argsApart : programArgsApart tc pr prog = true
  calls : callsTyped tc prog = true
  tailArgs : tailArgsFromParams tc pr prog = true
  rows : rowsCover tc pr prog = true
  writes : writesFromRows prog = true
  refArgs : refArgsApart tc pr prog = true
  names : namesFormed prog = true
  transfers : transfersFollowTailCalls prog = true
  places : programPlacesNamed tc pr prog = true
  cells : LawfulCells tc

/-- The row of one frame at a node of its body: the program's tables, the
frames of its strand, the valuation, the state on entry to the node, the store
and the trace the row starts from, and which reference bindings hold a run of
elements. -/
structure RowSite (P T : Type) where
  tc : TypeCells T
  pr : Nat → Nat → Query T → Bool
  prog : OwnProgram T
  nodeOf : NodeMap P T
  frames : List (Frame P)
  f : Frame P
  fn : Nat
  j : Nat
  b : Body T
  node : Node T
  input : AState T
  val : Valuation
  entry : Store
  history : History
  runs : String → Option Bool

namespace RowSite
variable (d : RowSite P T)

/-- The context the node's events are judged in. -/
def context : Ctx T := ctxAt d.tc (d.pr d.fn) d.b d.j

/-- The declared types of a store's roots. -/
def types (s : Store) : Root → Option T := stackRootTy d.prog d.nodeOf d.frames s

/-- The analysis's state after the events `pre` of the node. -/
def after (pre : List (Ev T)) : AState T := pre.foldl (fun s e => (evStep d.context s e).1) d.input

/-- What holds of the frame and the store as the row starts: the site is a node
of a judged program, at the top of its strand's stack; its constants are of
their types [CONST-2]; and the frame agrees with the analysis's state on entry
to the node, its targets' identities included. -/
structure Entered : Prop where
  bodies : BodiesJudged d.tc d.pr d.prog
  top : ∃ callers, d.frames = d.f :: callers
  point : d.nodeOf d.f.point = some (d.fn, d.j)
  body : d.prog[d.fn]? = some d.b
  atNode : nodeAt? d.tc d.prog d.pr d.fn d.j = some (d.context, d.input, d.node)
  constants : constantsHeld d.tc d.prog d.entry = true
  agrees : frameAgrees d.tc d.val d.entry d.history (d.types d.entry) d.b d.f.act [] [] d.input = true
  shared : ∃ G, frameShared d.tc d.val d.entry (d.types d.entry) d.b d.f.act G d.input

/-- What the judgment's answers at the node mean in the store the row starts
from: each question answered yes holds (`ProvesHolds`), and each answer that
two places are apart has its ground (`apartGround`). -/
structure Judged : Prop where
  answers : ∀ v, KeyVals d.val v → ∀ q, d.pr d.fn d.j q = true → q.holds d.tc v d.entry d.f.act = true
  grounds : ∀ p q, d.pr d.fn d.j (.apart p q) = true →
    apartGround d.tc (d.pr d.fn d.j) d.b d.val d.entry d.f.act p q = true

end RowSite

/-- What a reference variable of a body, or the temporary of an argument passed
to one, holds in a store is a run of elements exactly where the declaration
says so, and selected entries of a map exactly where it says these [REF-4].
Nothing is said of one that holds no reference. -/
def RefKinded (tc : TypeCells T) (b : Body T) (runs : String → Option Bool) (s : Store) (act : ActId)
    (x : String) : Prop :=
  ∀ (κ : Kind T) (h : Held) (sel : Sel), bindingKind b runs x = some κ → κ = .ref ∨ (∃ entries, κ = .run entries) →
    s.root? (.binding act x) = some h → h.sel? = some sel → κ.admits tc h

/-- `RefKinded` of every variable and argument temporary. -/
def RefsKinded (tc : TypeCells T) (b : Body T) (runs : String → Option Bool) (s : Store) (act : ActId) : Prop :=
  ∀ x, RefKinded tc b runs s act x

/-- `RefKinded` of every declared variable. -/
def DeclaredRefsKinded (tc : TypeCells T) (b : Body T) (runs : String → Option Bool) (s : Store) (act : ActId) : Prop :=
  ∀ x, isArgName x = false → RefKinded tc b runs s act x

/-- What the store `s` holds before an event, after the events `pre` of the
node, whose records are `prior`; `trace` is the trace then.

- `constants`: the constants are of their types.
- `live`: each live binding holds a value of its type.
- `entries`, `opened`: so does each place a reached reference parameter was
  passed, and each state the statement open on entry names, each at a place of
  that type.
- `held`: each reference variable the analysis holds valid holds what one of
  its locations selects, of its declared type (`selectedIn`), by live key sets.
- `shared`: it reads below its target under one map of the target identities.
- `params`: each reference parameter names what the row's start names.
- `wellFormed`, `apart`: the places a parameter was passed lie outside the
  activation, and in no state a statement of the body opens.
- `newest`: the newest record of a binding is of the reference it holds.
- `refs`: a declared variable that holds a reference holds a run exactly where
  it is declared to. -/
structure BoundaryFacts (d : RowSite P T) (pre : List (Ev T)) (s : Store) (trace : History)
    (prior : List RowEvent) : Prop where
  constants : constantsHeld d.tc d.prog s = true
  live : liveFit d.tc s d.b d.f.act [] (d.after pre) = true
  entries : ∀ l ∈ rowHoles d.entry d.b d.f.act [], ∃ t, holdsFitExcept d.tc s t l [] = true ∧
    placeTyped d.tc s (d.types s) t l = true
  opened : ∀ l ∈ d.b.openState d.j d.entry d.f.act, ∃ t o, l = ⟨.state o, []⟩ ∧
    d.types s l.root = some t ∧ holdsFitExcept d.tc s t l [] = true
  held : ∀ h ∈ (d.after pre).holders, h.invalid = none → ∃ w : RowSelection T,
    selectedIn d.tc d.val s trace (d.types s) d.b d.f.act (rowEntryTargets d.entry d.b d.f.act d.j) h w = true ∧
    w.held.qualified d.tc s (d.types s) d.b h = true ∧
    w.loc.knownTyped d.tc d.val s (d.types s) d.f.act = true ∧ selectorRootsLive s w.held = true
  shared : ∃ G, targetsShared d.tc d.val s (d.types s) d.b d.f.act G (d.after pre) = true
  params : ∀ x, rootSel s d.f.act (.refParam x) = rootSel d.entry d.f.act (.refParam x)
  wellFormed : heldWellFormed s d.f.act = true
  apart : StatesOpened d.b d.entry s d.f.act
  newest : ∀ (x : String) (sel : Sel) (ks : List Place),
    s.root? (.binding d.f.act x) = some (sel.capture ks) →
      (boundSoFar d.f.act prior).lookup x = none ∨ (boundSoFar d.f.act prior).lookup x = some (some sel)
  refs : DeclaredRefsKinded d.tc d.b d.runs s d.f.act

/-- Whether the reference variable `y` names, as the row starts, the state of
one of the objects `holding`, which holds a value of the type `y` declares. -/
def RowSite.NamesState (d : RowSite P T) (holding : List ObjId) (y : String) : Prop :=
  ∃ o ∈ holding, ∃ t, d.entry.root? (.binding d.f.act y) = some (.ref ⟨.state o, []⟩ []) ∧
    d.b.decl? y = some (t, .ref) ∧ d.types d.entry (.state o) = some t ∧
      holdsFitExcept d.tc d.entry t ⟨.state o, []⟩ [] = true

/-- An access a row makes in the store `u` after the records `prior` is the
node's access `sa`: at a place one of its locations selects, its written place
as resolved then. -/
def Makes (d : RowSite P T) (u : Store) (prior : List RowEvent) (a : Access) (sa : SAccess T) : Prop :=
  a.claim = false ∧ accessMatches d.tc d.val d.entry u d.f.act [a.place] a sa = true ∧
    accessHeld d.context d.val d.entry u (d.types u) d.f.act prior a sa = true

/-- From the row `row` in the store `s` after the records `prior`, a row has
made the node's accesses `made`, in order, and stands at `row'` in the store
`u` after the records `acc`. -/
inductive EventMoves (d : RowSite P T) (r : StrandReach) (row : Row P) (s : Store) (prior : List RowEvent) :
    List (SAccess T) → Row P → Store → List RowEvent → Prop where
  | start : EventMoves d r row s prior [] row s prior
  | step {made : List (SAccess T)} {row' next : Row P} {u t : Store} {acc added : List RowEvent} {a : Access}
      {sa : SAccess T} : EventMoves d r row s prior made row' u acc → Makes d u acc a sa →
      RowAdvance r row' u a added next t → EventMoves d r row s prior (made ++ [sa]) next t (acc ++ added)

end

/-- OWN-1, OWN-7, OWN-17, REF-1, REF-4 and TYPE-1: each read or consumption an
event makes gives a value of the kind chapter 7's view gives its place, where
the store holds before the event what the analysis says there, whatever the
event has read and consumed since; and so does each read of a guard, in the
store its statement's bindings name the states of its objects in [SHARE-2]. -/
def EventReadsTyped : Prop :=
  ∀ (P T : Type) [DecidableEq T] (d : RowSite P T), d.Entered →
    (d.Judged → d.node.transfers = false →
      ∀ (pre post : List (Ev T)) (e : Ev T) (left right : List (SAccess T)) (sa : SAccess T) (r : StrandReach)
        (row row' : Row P) (s u : Store) (trace : History) (prior acc : List RowEvent) (a : Access)
        (holding : List ObjId) (h : Held),
        d.node.evs = pre ++ e :: post → BoundaryFacts d pre s trace prior →
        evAccesses (keyWidths d.val) d.context (d.after pre) pre.length e = left ++ sa :: right → sa.kind ≠ .write →
        EventMoves d r row s prior left row' u acc → Makes d u acc a sa → a.defined u holding = true →
        u.get? a.place = some h → Kind.admitsAt d.tc (accessKind d.context d.runs sa) h) ∧
    ∀ (x : String) (p : RPlace T) (guard : AtomicHead T) (holding : List ObjId) (sa : SAccess T) (q : Place) (h : Held),
      d.node.evs = [.atomicBegin x p guard] → (∀ y ∈ (Ev.atomicBegin x p guard).begun, d.NamesState holding y) →
      RefsKinded d.tc d.b d.runs d.entry d.f.act →
      sa ∈ guardReads (keyWidths d.val) d.context d.input d.node → Makes d d.entry [] { kind := .read, place := q } sa →
      ({ kind := .read, place := q } : Access).defined d.entry holding = true → d.entry.get? q = some h →
      Kind.admitsAt d.tc (accessKind d.context d.runs sa) h

section
variable {C P T : Type} [Code C P] [DecidableEq T]

/-- At each machine an execution reaches, a strand that owes nothing holds in
the reference variables of its running frame, and in the temporaries of a
self-tail call's arguments, runs exactly where they are declared to hold them
(`RefsKinded`). So do the declared variables before each event of the row it
runs, where the row's node is no transfer: these are the stores the event's
reads are judged from. The frame invariant judges what a reference selects by
its declared type, which a run of one element and a reference to one place may
share, so it does not say which of the two a variable holds. -/
def ReferencesKinded (R : Realized C P T) (runs : Nat → String → Option Bool) : Prop :=
  ∀ (m : Machine P) (s : StrandId) (st : Strand P) (f : Frame P) (callers : List (Frame P)) (fn j : Nat) (b : Body T),
    Reaches R.code R.env (Machine.start R.code) m → m.ended = none → m.strand? s = some st → st.pending = [] →
    st.frames = f :: callers → R.nodeOf f.point = some (fn, j) → R.prog[fn]? = some b →
    RefsKinded R.tc b (runs fn) m.store f.act ∧
      (st.mode = .run → ∀ (input : AState T) (node : Node T) (pre post : List (Ev T)) (e : Ev T) (row : Row P)
        (u : Store) (acc : List RowEvent),
        nodeAt? R.tc R.prog R.pr fn j = some (ctxAt R.tc (R.pr fn) b j, input, node) → node.transfers = false →
        node.evs = pre ++ e :: post → RowPrefix st.reach (Code.rowAt R.code f.point f.act) m.store row u acc →
        (RowEvent.accesses acc).length =
          (nodeAccesses (keyWidths (R.val m f)) (ctxAt R.tc (R.pr fn) b j) input pre).length →
        DeclaredRefsKinded R.tc b (runs fn) u f.act)

end

/-! ## What makes a reference variable hold a run

`ReferencesKinded` is of every machine reached. The program decides it: which
reference variables hold a run is fixed where each is formed, bound or passed,
so a table of them is checked against the program's events and the arguments
its entry starts with (`referencesFormed`, #762).
`OwnProofs/ReferenceTracking.lean` proves `ReferencesKinded` from the check
and the ownership premises. -/

section
variable {T : Type}

/-- Whether a selection is a run of elements, and then whether a map's selected
entries [REF-4]. -/
def Sel.run? : Sel → Option Bool
  | .one _ => none
  | .elems b _ => some b.keyed

/-- Whether a step selects a run of elements, and then whether a map's selected
entries [REF-4]. A referent step selects what the reference it follows does,
which `placeRun` reads from the table. -/
def StepR.run? : StepR T → Option Bool
  | .keys _ => some true
  | .segment .. | .range .. | .segAll _ | .page .. | .part .. => some false
  | .deref | .field _ | .payload .. | .index .. | .key _ | .measure _ => none

/-- Whether a written place selects a run: its last step says so, or, for a
bare referent `r^`, the table of `r` [REF-1]. -/
def placeRun (runs : String → Option Bool) (p : RPlace T) : Option Bool :=
  match p.steps.getLast? with
  | none => none
  | some .deref =>
    match p.root with
    | .binding r => runs r
    | _ => none
  | some s => s.run?

/-- Whether each reference argument of a call of `g` selects a run exactly
where its parameter is declared to hold one; the first argument is the
callee's parameter `skip` [FN-1]. -/
def argsKinded (prog : OwnProgram T) (runs : Nat → String → Option Bool) (fn g : Nat) (args : List (Arg T))
    (skip : Nat) : Bool :=
  (List.range args.length).all fun i =>
    match args[i]?, (prog[g]?).bind (·.params[i + skip]?) with
    | some (.ref p), some x => placeRun (runs fn) p == runs g x.1
    | _, _ => true

/-- Whether an event of a body of `fn` gives each reference variable it binds,
and each reference parameter it passes an argument to, a run exactly where the
table says so. A payload binder and each binding of an atomic statement hold
one place, and an update's target is its callee's first parameter. -/
def Ev.referencesFormed (prog : OwnProgram T) (runs : Nat → String → Option Bool) (fn : Nat) : Ev T → Bool
  | .formRef r p => placeRun (runs fn) p == runs fn r
  | .formRange r .. => runs fn r == some false
  | .formEntries r .. => runs fn r == some true
  | .selectRef _ _ binders => binders.all fun x => runs fn x.1 == none
  | .atomicBegin x h g => (Ev.atomicBegin x h g).begun.all fun y => runs fn y == none
  | .call g args .. => argsKinded prog runs fn g args 0
  | .update _ g args _ => argsKinded prog runs fn g args 1
  | _ => true

/-- Whether the table `runs` says of each reference variable of each body
whether it holds a run, where every event that gives it a reference does: a
formation, a payload binder, an atomic statement's binding, and a reference
argument, those the program's entry starts with among them. A variable is of
one kind through its body [REF-1, TYPE-8]. -/
def referencesFormed (prog : OwnProgram T) (runs : Nat → String → Option Bool) (start : List (String × Held)) : Bool :=
  ((List.range prog.length).all fun fn =>
    (prog[fn]?).all fun b => b.nodes.all fun n => n.evs.all (Ev.referencesFormed prog runs fn)) &&
  (prog[0]?).all fun b => start.all fun x =>
    !b.isRef x.1 || x.2.sel?.all fun sel => sel.run? == runs 0 x.1

end

end Kernel
