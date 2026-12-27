import Whitefoot.DescribeStatements
import Whitefoot.KnownReferents
import Whitefoot.PathStands

/-!
# The parts of `RowTakesActs` (part L8)

A row executes a statement by walks, each of an expression, a place or a
guard, and by writes; the acts of its edge do the same (`exprActs`,
`placeActs`). `research/investigations/spec-redesign/LEAN-L8/1881.md` compares
the two orders form by form, and `LEAN-L8/1911.md` says how each part is to be
proved.

- `ExpressionsTakeActs`: one walk, from an arrival part of the way along an edge
  (#2181, #2182), and the walk of a call's arguments (#2154).
- `ReferencesSelect` (`DescribeStatements.lean`, #2161): one reference.
- `ReferentsLedAlike` (#2191): that a subscript below a parameter's referent leads to
  one slot in the version and in the store.
- `RootKeysKept`: that a reference to a root the source knows has the key sets the
  root is reached under.
- `WritesTakeActs` (#2010): one write of the function's own, and that the
  versions still follow the store after an act that changes it.
- `FormsTakeActs`: each form of a statement, from those before it. It is cut
  after the step that executes the row. `FormsReachEdges` (#2025) says that the
  step takes the acts of an edge, and `EdgesReachArrivals` (#2026) that the
  machine at the next arrival is what they leave. `LEAN-L8/1911.md` says why it
  is cut there. The first finds which write, release or walk of the row an act
  is (`RowWrites`, `RowReleases`, `RowPrefix`), that the arrival has the
  complete values the row can read (`KeepsComplete`), and that the acts so far
  keep the references valid that the row does (`InRow`).

`DescribeProof/Rows.lean` proves that they give `RowTakesActs`, and
`FormsTakeActs` from its two halves. A walk and a write are stated apart from
the statement's form, so no part but `FormsTakeActs` speaks of forms.

A walk is said of the expressions and places that the reading types, each at
the position it types them at (`typedExprs`, `Walked`): the steps of a place
and the type of a value have no other source. A proof clause's are not
executed, and a guard's are typed inside its block. A place with no steps
needs no such source, so `Walked` admits every one whose name is in scope,
those that no row evaluates among them. That the acts name the storage the
walk finds is said only while the place is in use (`PlaceAt.InUse`).
-/

namespace Kernel

/-! ## A walk of a row -/

/-- A guard's test `W`, which goes on with the value it finds, ends as the walk's
end says from the store `s`, as a part of a row does (`Walks`). It writes
nothing [SHARE-3]. -/
def TestWalks {α : Type} (holding : List ObjId) (s : Store) (W : (α → Row Bool) → Row Bool) : WalkEnd α → Prop
  | .gives s' _ x => s' = s ∧
      ∀ k acc, ∃ acc', evalTest holding (rowTest (W k)) s acc = evalTest holding (rowTest (k x)) s acc'
  | .stops why => ∀ k acc, evalTest holding (rowTest (W k)) s acc = .error why

section Taken

variable {σ : StateSetting}

/-- The acts of a walk, from the arrival `a` in the state `st`, are what the
walk's end says. A walk that gives a value takes them all, in the store the
walk left; `leaves` holds of its events and the arrival the acts leave, and
`says` of the value. A walk that stops for a reason of an
operation's takes the acts before a site that is undefined, and asks nothing of
the acts after it; the site is an act of the walk, or the act after the walk
that uses the place it was to find (`target`). -/
def WalkTaken {α : Type} (st : State σ) (acts : List (Act σ)) (a : ArrivalAt σ) (held : SValuation → Prop)
    (leaves : List RowEvent → ArrivalAt σ → Prop) (says : ArrivalAt σ → SValuation → α → Prop)
    (target : List ActPath) : WalkEnd α → Prop
  | .gives store events x => ∃ a1 out, ActsTaken σ st acts a a1 held out ∧ a1.store = store ∧ leaves events a1 ∧
      ∀ v, out v → CoversUnder σ (st.applyAll acts) a1 v → says a1 v x
  | .stops why => stuckOwner why = some .operations →
      (∃ pre rest act post a1 out, acts = pre ++ rest ++ act :: post ∧ ActsTaken σ st pre a a1 held out ∧
        ∀ v, out v → CoversUnder σ (st.applyAll pre) a1 v → UndefinedBefore σ (st.applyAll pre) v pre rest act) ∨
      ∃ pre rest a1 out, acts = pre ++ rest ∧ ActsTaken σ st pre a a1 held out ∧ target ≠ [] ∧
        ∀ v, out v → CoversUnder σ (st.applyAll pre) a1 v →
          ∀ act p, p ∈ target → act.place? = some p →
            UndefinedBefore σ (st.applyAll pre) v pre rest act

/-- The paths by which an act can use a place: below its root, and through the
reference it is reached by. -/
def PlaceAt.paths (q : PlaceAt) : List ActPath :=
  (q.root.map fun r => ⟨.root r, q.path⟩).toList ++ (q.through.map fun ref => ⟨.through ref, q.path⟩).toList

/-- A place as the acts reach it is the storage `p`: the root's path selects
it, and so does the one target the reference has, whichever the code knows. A
place reached through no reference is of a binding of the function's own, and
the reference another is reached through is valid at the arrival and resolves
in its store [REF-2]. The walk that found the place says so of the reference:
it read the binding, or an act of the walk made the value. -/
def PlaceAt.Is (q : PlaceAt) (st : State σ) (a : ArrivalAt σ) (v : SValuation) (p : Place) : Prop :=
  (∀ r, q.root = some r → placeUnder σ st v r q.path = some p ∧ (q.through = none → referentBinding r = none)) ∧
    ∀ ref, q.through = some ref → (∃ t,
      (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t] ∧
        throughPlace σ st v a.store ref t q.path = some p) ∧
      referenceValid st a v ref = true ∧ TemporaryResolves σ st v a.store ref

/-- The key sets a place is reached with: those of the reference it is reached
through, and none where no reference leads to it [REF-2]. -/
def PlaceAt.Keys (q : PlaceAt) (st : State σ) (v : SValuation) (keys : List Place) : Prop :=
  match q.through with
  | none => keys = []
  | some ref => (contentIn (evalAll σ v st) (st.canon ref)).map Held.selectors = some keys

/-- The state and the acts still to come on the edge have the place in use. A
place reached through no reference has its root in the state, a place with
steps is one that a later act goes to, or to a part of it, and where the code
does not know the root, every way to the point gives the reference a place.
Without the first, a name whose binding has left the state, as at the end of an
edge that leaves its block, would have to be found there. Without the second, so
would a payload of a value that an act has replaced by one of another variant.
Without the third, so would the referent of a reference that one arm of a
conditional put to a binding of its own, whose targets the state has of the other
arm alone (`copiedUnknown` in `Fixtures/SelectedReferences.lean`). Each act through
a reference asks the third where it is formed. -/
def PlaceAt.InUse (q : PlaceAt) (st : State σ) (later : List (Act σ)) : Prop :=
  (q.through = none → ∀ r, q.root = some r → (st.rootVer r).isSome = true) ∧
    (q.path = [] ∨ ∃ act ∈ later, ∃ p ∈ q.paths, ∃ more, act.place? = some ⟨p.base, p.path ++ more⟩) ∧
      (q.root = none → ∀ ref, q.through = some ref → st.placesKnown ref = true)

/-- What the walks of a statement read names by, as `symEdgesOf` gives it to
the edges: the statement's own trees and the reads of the point; the trees
over held values, where the statement or the expression its stage evaluates
moves a part (`heldMoves`), at the phase the symbolic code has the point at;
and the guard at the entry of an atomic statement, which
reads the bindings of its block before the block can reassign them. With each
are the position its types are read at and the tree the source wrote for one of
its trees, by which the reading types it. -/
def rowReads (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) (pt : SourcePt) :
    List (Tree × ActReads σ × Nat × SPos × (Tree → Tree)) :=
  match stmtAt f.body pt.pos with
  | none => []
  | some s0 =>
    let s := s0.stmt
    let fuel := s.tokens.length * 4 + 8
    let rd : ActReads σ :=
      { names := scopeAt f pt.pos, referent := referentAt f pt.pos, place := referentPlaceAt f pt.pos,
        litTy := sp.litTy, exprTy := sp.exprTy f pt.pos, measure := measured? prm src }
    (s, rd, fuel, pt.pos, id) ::
      ((heldMoves prm src f pt.pos (SPt.of pt).phase).map fun m =>
        (m.stmt, { rd with names := m.names pt.pos ++ rd.names, exprTy := fun e => rd.exprTy (m.written e) },
          fuel, pt.pos, m.written)) ++
      if pt.phase == 0 && s.prod == "atomic_stmt" && !(atomicTargets s).isEmpty then
        [(s, guardReadsAt sp f pt.pos s rd, fuel, pt.pos ++ [0, 0], id)]
      else []

/-- A place that is a binding, or the referent of one, with no step below it.
The rows walk such places that the source does not write: the held value a
destructuring takes apart, and the place an exchange's or an update's operand
refers to where the operand is a reference variable. Its walk reads at most
that reference, so it takes nothing of the reading's types. Any name in scope
is such a place, whether or not the statement mentions it. -/
def barePlace (p : Tree) : Bool :=
  match p.kids with
  | [.node "pbase" [.leaf _]] => true
  | [.node "pbase" [.leaf _], s] => isReferentStep s
  | _ => false

/-- A place whose steps the reading speaks of at the position `q`, `written`
giving the tree the source wrote: one it types there, or one with no steps to
speak of. -/
def Walked (f : SourceFn) (q : SPos) (written : Tree → Tree) (p : Tree) : Prop :=
  (q, written (placeExpr p)) ∈ typedExprs f ∨ barePlace p = true

/-- The value named `x` after the acts has the type the reading gives the
expression `e`, where it gives one. -/
def TypedAfter (rd : ActReads σ) (st : State σ) (acts : List (Act σ)) (e : Tree) (x : String) : Prop :=
  ∀ t, rd.exprTy e = some t → (st.applyAll acts).tyOf ((st.applyAll acts).canon x) = some t

/-- What the name `x` stands for has a content of its node's type, where it has
one. -/
def ValueTyped (st : State σ) (v : SValuation) (x : String) : Prop :=
  ∀ h t, contentIn (evalAll σ v st) (st.canon x) = some h → st.tyOf (st.canon x) = some t → typedHeld σ h t = true

/-- The name `x` stands in the state for `h`, a value of the type the reading
gives the expression `e`, where it gives one. An operation's operands are typed
by it, and so is what a return hands on. -/
def StandsFor (rd : ActReads σ) (st : State σ) (e : Tree) (x : String) (v : SValuation) (h : Held) : Prop :=
  contentIn (evalAll σ v st) (st.canon x) = some h ∧ ∀ t, rd.exprTy e = some t → typedHeld σ h t = true

end Taken

/-! ## Part of the way along an edge -/

/-- From where the acts of an edge of the point of frame `f` are taken: the
state `st0` there, the arrival and the valuations.

- `point`: the frame's point, at the reading of the newest machine.
- `called`: after the call the frame's row makes in place, at the call's
  continuation. The acts that evaluate its arguments lead to `a1`, where the
  call's evaluation leaves the row (`CalledInPlace`), and the arrival after the
  call is that one with the history the evaluation's records leave. The acts
  that follow are the row's own still: it takes the result, and may read more
  places before it writes. -/
inductive EdgeFrom (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt))
    (s : StrandId) (f : Frame SourcePt) :
    State (R.setting src) → ArrivalAt (R.setting src) → (SValuation → Prop) → Prop
  | point (st0 : State (R.setting src)) (inputs : SValuation → Prop) :
      R.stateAt src (SPt.of f.point) = some st0 →
      R.Standing src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs →
      EdgeFrom R src m prior s f st0 (R.reading src m prior s f) inputs
  | called (q : SPt) (before after : List (Act (R.setting src))) (info : CallInfo (R.setting src))
      (st : State (R.setting src)) (inputs args : SValuation → Prop) (a1 : ArrivalAt (R.setting src))
      (targs : List String) (own : List RowEvent) (r : Owned) :
      SymCode.into (R.symbolic src) q = .continuation (SPt.of f.point) before info after →
      R.stateAt src (SPt.of f.point) = some st →
      R.Standing src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs →
      ActsTaken (R.setting src) st before (R.reading src m prior s f) a1 inputs args →
      CalledInPlace R src m s f info.callee targs a1.store own r → ValidAs m s f.readAct own (st.applyAll before) a1 →
      EdgeFrom R src m prior s f (callContinuation (R.setting src) (st.applyAll before) info)
        { a1 with history := R.history src (m.afterRow s a1.store own).trace }
        (FromCall (st.applyAll before) info a1 { a1 with history := R.history src (m.afterRow s a1.store own).trace }
          (.owned r) args)

/-- The arrival `a`, in the state `st`, is part of the way along an edge from
the point of frame `f`, `acts` being what the edge does next: the acts before
them are taken from where the edge's acts are (`EdgeFrom`). -/
def OnEdge (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt)) (s : StrandId)
    (f : Frame SourcePt) (acts : List (Act (R.setting src))) (st : State (R.setting src))
    (a : ArrivalAt (R.setting src)) (held : SValuation → Prop) : Prop :=
  ∃ st0 a0 before after inputs,
    (SPt.of f.point, some st0, before ++ acts ++ after) ∈ (R.symbolic src).transfers (R.derives src) ∧
      st = st0.applyAll before ∧ EdgeFrom R src m prior s f st0 a0 inputs ∧
      ActsTaken (R.setting src) st0 before a0 a inputs held

/-- Whether each reference of the state's roots that is valid after the trace
`t` is valid at the arrival. -/
def keepsValid {σ : StateSetting} (st : State σ) (act : ActId) (t : Array Event) (a : ArrivalAt σ) : Bool :=
  st.roots.all fun r => !Kernel.refValid t (.binding act r.1) || σ.refValid a.history (.binding act r.1)

/-- Each reference of the state's roots that is valid after the records `acc` of
the strand's row is valid at the arrival. -/
def ValidWith {P : Type} {σ : StateSetting} (m : Machine P) (s : StrandId) (act : ActId) (acc : List RowEvent)
    (st : State σ) (a : ArrivalAt σ) : Prop :=
  keepsValid st act (m.emit s (acc.map RowEvent.toEvKind)).trace a = true

/-- What a part of the row with the events `events`, begun after the records
`acc`, leaves of validity. Its acts lead from the arrival `a` in the state `st`
to `a1` in `st1`. The references valid with its events too are valid at `a1`,
as `InRow` asks of the next part. Where `a` had exactly the references valid
then, so has `a1`: with the first alone, a reference that the part ends could
stay valid, and the moment of the next arrival (`Moment`) would not follow. -/
def ValidOn {P : Type} {σ : StateSetting} (m : Machine P) (s : StrandId) (act : ActId) (acc events : List RowEvent)
    (st : State σ) (a : ArrivalAt σ) (st1 : State σ) (a1 : ArrivalAt σ) : Prop :=
  ValidWith m s act (acc ++ events) st1 a1 ∧ (ValidAs m s act acc st a → ValidAs m s act (acc ++ events) st1 a1)

/-- The arrival has each root where the reading of the frame has it, but for the
states of objects that atomic statements open on the way: such a root, named for the
binding that refers to the object (`referentBinding`), is at the object's state. An
act that places a root is taken wherever the place is fresh (`FreshPlacement`), and
the row puts a binding at the activation's own. -/
def RootsPlaced (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt))
    (s : StrandId) (f : Frame SourcePt) (a : ArrivalAt (R.setting src)) : Prop :=
  ∀ r, a.place r = (R.reading src m prior s f).place r ∨
    referentBinding r ≠ none ∧ ∃ o, a.place r = some { root := .state o, path := [] }

/-- The strand's row, which made the records `acc` so far, stands at the
arrival `a` on an edge from the point of its frame (`OnEdge`): each reference
of the state's roots that is valid after those records is valid there [REF-2].
Without it the acts may be taken into an arrival under which no reference is
valid, where a walk's reads through one could not be taken. Where the row left
releases of owners the next state still has, which the last acts make, the
records before each of these acts have those before it too (`RowReleases`).

The other direction does not hold part of the way: a row that consumes first
has ended a reference that the acts, which consume last, have not. The acts
that read then read what the row read before it. Where the run
admits a valuation there, the roots are where the row has them (`RootsPlaced`). -/
def InRow (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt)) (s : StrandId)
    (f : Frame SourcePt) (acc : List RowEvent) (acts : List (Act (R.setting src))) (st : State (R.setting src))
    (a : ArrivalAt (R.setting src)) (held : SValuation → Prop) : Prop :=
  OnEdge R src m prior s f acts st a held ∧ ValidWith m s f.readAct acc st a ∧
    ∀ v, held v → CoversUnder (R.setting src) st a v → RootsPlaced R src m prior s f a

/-! ## The complete values of two stores -/

mutual
/-- Whether a value has every part, no part of it consumed. A map's entry that
was consumed has a cell with no payload (`Sparse`), and a mark's copy has
entries that hold no value from the start. -/
def Owned.complete : Owned → Bool
  | .agg _ _ ps => Parts.complete ps
  | .keyed s => Sparse.complete s
  | _ => true

def Parts.complete : Parts → Bool
  | .nil => true
  | .vacant _ => false
  | .full v r => Owned.complete v && Parts.complete r

def Sparse.complete : Sparse → Bool
  | .nil numbers => decide (numbers ≠ .filled .hole)
  | .cell _ ps r => (ps.length != 0 && Parts.complete ps) && Sparse.complete r
end

/-- The same of what a place holds. A reference has no parts. -/
def Held.complete : Held → Bool
  | .owned v => v.complete
  | _ => true

/-- Whether what a place holds has no parts: a scalar, a handle or a
reference. A consumption below a place leaves none there. -/
def Held.isLeaf : Held → Bool
  | .owned (.agg ..) | .owned (.keyed _) => false
  | _ => true

/-- What the store `t` of an arrival has of the store `s` a row reads. The
other direction is not said: `s` may lack what a row has consumed and an act
has not (`DescribeProof/Complete.lean`).

- `kept`: each complete value `s` holds at a place, `t` holds there.
- `references`: each reference `t` holds at a root, `s` holds there. A row takes
  owned values alone, so it leaves the binding of a reference as it was.
- `leaves`: where both hold something at a place and `t` holds a value of no
  parts or a reference, they hold the same. A walk from the arrival goes on by
  the index or the reference it finds in `t`, and the row by what it finds in
  `s`: without this, `s` could hold a value with a part missing where `t` holds
  an index, and the two would go on to different places. -/
structure KeepsComplete (s t : Store) : Prop where
  kept : ∀ p h, s.get? p = some h → h.complete = true → t.get? p = some h
  references : ∀ r h, t.root? r = some h → h.targets.isNone = false → s.root? r = some h
  leaves : ∀ p h h', s.get? p = some h → t.get? p = some h' → h'.isLeaf = true → h = h'

/-! ## Evaluation (#2181, #2182, #2154) -/

/-- Each walk takes its acts. A walk of a strand's row is one the row came to
stand before, with the records `acc` (`RowPrefix`), and the complete values the
row can read there are in the arrival's store (`KeepsComplete`). Otherwise the
row could stop at an index whose value in the arrival is another, and the walk
from the arrival go on to a reference the row never reads. After a walk of a
row that gives its result, the arrival has the validity its events leave
(`ValidOn`), as `InRow` asks of the next. The names of a statement are those of
the activation it belongs to, for an overlap member the one that reached the
site.

- `values`: an expression that enters no function, whose value the name
  `exprActs` gives it has, a value of the expression's type (`StandsFor`).
  However the walk ends, the acts give that name a node of the type the reading
  gives the expression (`TypedAfter`), which is what a condition, a scrutinee,
  an argument and an operation are formed by.
- `places`: a place, found where the store has one there and the edge still
  uses it (`PlaceAt.InUse`), `later` being acts of the edge after the walk's.
  It is walked with the fuel of the reading or less, as the place inside an
  atom is: the row of a statement that moves a part takes such a place.
- `guards`: the guard of an atomic statement, tested under the object it
  takes, in the store the acts before it leave. They begin at the machine that
  tests it, whose row has bound the statement's reference already: the act
  that binds it can put there what is there, and it is asked that it did, so
  that the two stores hold the same at every root, though not as one list
  (`Fixtures/RowActsInstances.lean`). What chapter 7 says of a guard's reads is
  said of the machine's store, while no other strand holds the object
  (`HeadersMatchTheirStatements`), as where a statement is tested
  (`atomicStep`). The execution has not ended there, as chapter 7 asks too.
  The test is not part of a row, so its records are none.
- `handles`: the place of an atomic statement's handle, found again for a
  strand that waits at the statement, from an arrival with no record of a row
  (`InRow`). The edge into the block finds it before it binds the statement's
  reference, at the machine that tests the guard, where the row that found it
  is over. What it says is what `places` does.
- `calls`: the arguments of a call the row makes or starts (`CallsTake`). -/
structure ExpressionsTake (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop where
  values : ∀ s f strand, Ready m s f → m.strand? s = some strand →
    ∀ fn, (R.source src).fn? f.point.fn = some fn →
    ∀ tree rd fuel q w,
      (tree, rd, fuel, q, w) ∈ rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point →
    ∀ e, (q, w e) ∈ typedExprs fn → ∀ name acts x,
      exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel name e = some (acts, x) →
    ∀ st a held acc, InRow R src m prior s f acc acts st a held →
    TypedAfter rd st acts e x ∧
    ((∃ k s0, RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
        (withExpr (R.params src) (R.source src) f.readAct rd.names fuel e k) s0 acc ∧ KeepsComplete s0 a.store) →
      ∀ fin : WalkEnd Held, Walks (Q := SourcePt) strand.reach a.store
          (withExpr (R.params src) (R.source src) f.readAct rd.names fuel e) fin →
        WalkTaken st acts a held (fun events a1 => ValidOn m s f.readAct acc events st a (st.applyAll acts) a1)
          (fun _ v h => StandsFor rd (st.applyAll acts) e x v h) [] fin)
  places : ∀ s f strand, Ready m s f → m.strand? s = some strand →
    ∀ fn, (R.source src).fn? f.point.fn = some fn →
    ∀ tree rd fuel q w,
      (tree, rd, fuel, q, w) ∈ rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point →
    ∀ n ≤ fuel, ∀ p, p.prod = "place" → Walked fn q w p →
    ∀ name acts at_, placeActs rd name n p = some (acts, at_) →
    ∀ later st a held acc, InRow R src m prior s f acc (acts ++ later) st a held →
    (∃ k s0, RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
      (withPlace (R.params src) (R.source src) f.readAct rd.names n p k) s0 acc ∧ KeepsComplete s0 a.store) →
    ∀ fin : WalkEnd KeyedPlace, Walks (Q := SourcePt) strand.reach a.store
        (withPlace (R.params src) (R.source src) f.readAct rd.names n p) fin →
      WalkTaken st acts a held (fun events a1 => ValidOn m s f.readAct acc events st a (st.applyAll acts) a1)
        (fun a1 v place => a1.store.placeExists place.place = true → at_.InUse (st.applyAll acts) later →
          at_.Is (st.applyAll acts) a1 v place.place) at_.paths fin
  guards : m.ended = none →
    ∀ s f strand callers o header seen next, m.strand? s = some strand → strand.pending = [] →
    strand.mode = .atomic o header seen next → strand.frames = f :: callers →
    m.strands.any (fun y => y.id != strand.id && y.holding.contains o) = false →
    ∀ fn, (R.source src).fn? f.point.fn = some fn →
    ∀ tree rd fuel q w,
      (tree, rd, fuel, q, w) ∈ rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point →
    ∀ g, atomicGuard? tree = some g → (q, w g) ∈ typedExprs fn → ∀ name acts x,
      exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel name g = some (acts, x) →
    ∀ st a held, InRow R src m prior s f [] acts st a held →
    TypedAfter rd st acts g x ∧
    ((∀ r, a.store.root? r = m.store.root? r) → (∀ i, i ∈ a.store.acts ↔ i ∈ m.store.acts) →
      ∀ fin : WalkEnd Held, TestWalks [o] a.store
          (withExpr (R.params src) (R.source src) f.readAct rd.names fuel g) fin →
        WalkTaken st acts a held (fun _ _ => True) (fun _ v h => StandsFor rd (st.applyAll acts) g x v h) [] fin)
  handles : m.ended = none →
    ∀ s f strand callers o header seen next, m.strand? s = some strand → strand.pending = [] →
    strand.mode = .atomic o header seen next → strand.frames = f :: callers →
    ∀ fn, (R.source src).fn? f.point.fn = some fn →
    ∀ tree rd fuel q w,
      (tree, rd, fuel, q, w) ∈ rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point →
    ∀ x p, (x, p) ∈ atomicTargets tree → Walked fn q w p →
    ∀ name acts at_, placeActs rd name fuel p = some (acts, at_) →
    ∀ later st a held, InRow R src m prior s f [] (acts ++ later) st a held →
    ∀ fin : WalkEnd KeyedPlace, Walks (Q := SourcePt) strand.reach a.store
        (withPlace (R.params src) (R.source src) f.readAct rd.names fuel p) fin →
      WalkTaken st acts a held (fun events a1 => ValidOn m s f.readAct [] events st a (st.applyAll acts) a1)
        (fun a1 v place => a1.store.placeExists place.place = true → at_.InUse (st.applyAll acts) later →
          at_.Is (st.applyAll acts) a1 v place.place) at_.paths fin
  calls : CallsTake R src env start m prior

/-! ## Writes (#2010) -/

/-- The place and the content of one write of the function's own, or of the
binding a declaration makes, as the act gives them. The binding's root is its own
and stands for no referent, and what it is given is a value. -/
def WrittenAt {σ : StateSetting} (st : State σ) (v : SValuation) (a : ArrivalAt σ) (p : Place) (h : Option Held) :
    Act σ → Prop
  | .write root path w _ => placeUnder σ st v root path = some p ∧ WriteGives st (evalAll σ v st) h w
  | .through ref path w _ =>
    (∃ t, (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t] ∧
      throughPlace σ st v a.store ref t path = some p) ∧ WriteGives st (evalAll σ v st) h w
  | .declare _ root x _ =>
    referentBinding root = none ∧ a.place root = some p ∧ h = contentIn (evalAll σ v st) (st.canon x) ∧
      h.isSome = true
  | _ => False

/-- What a write of the function's own has beside its place and its content. A
write at a root is of a binding of the function's own, and the parameters'
referents are written through references alone. A consumption takes a whole
binding: a part is moved by a write of what is left. A write through a
reference leaves a value, and the reference is valid and resolves in the store
[REF-2], which is what the walk that found the place says of it
(`PlaceAt.Is`). A value written, or given to a new binding, is one of its
type (`ValueTyped`), as its evaluation says. -/
def WriteStands {σ : StateSetting} (st : State σ) (v : SValuation) (a : ArrivalAt σ) : Act σ → Prop
  | .write root path w _ =>
    referentBinding root = none ∧ (w = .consumed → path = []) ∧ ∀ x, w = .value x → ValueTyped st v x
  | .through ref _ w _ =>
    w ≠ .consumed ∧ referenceValid st a v ref = true ∧ TemporaryResolves σ st v a.store ref ∧
      ∀ x, w = .value x → ValueTyped st v x
  | .declare _ _ x _ => ValueTyped st v x
  | _ => True

/-- Whether an act is a write of the function's own, at a place or through a
reference. -/
def Act.writes {σ : StateSetting} : Act σ → Bool
  | .write .. | .through .. => true
  | _ => false

/-- Whether an act changes the store and says what it leaves there: a write of
a value, a consumption, or a binding's coming to exist. An effect stands for
whatever a call leaves [EFF-1], and no act of the function's own is one. -/
def Act.changesStore {σ : StateSetting} : Act σ → Bool
  | .write _ _ w _ | .through _ _ w _ => decide (w ≠ .effect)
  | .declare .. => true
  | _ => false

/-- Whether what an act writes has the type of the place it is written at, in
the state before the act: that of the path in the root's version, or in the
referent of the reference it goes through. A consumption leaves nothing there,
and a declaration makes a root of its value's own type. Forming the act asks
this of a whole root alone (`Act.formedIn`), so the rest is the source's typing
of the statement. An effect stands for whatever a call leaves [EFF-1], which
has no type here; no act of the function's own is one. -/
def Act.WritesTyped {σ : StateSetting} (st : State σ) : Act σ → Prop
  | .write root path (.value x) _ => ∀ ty, st.versionType root path = some ty → st.tyOf (st.canon x) = some ty
  | .through ref path (.value x) _ =>
    ∀ ty, ((st.tyOf (st.canon ref)).bind σ.referent).bind (pathTy σ · path) = some ty →
      st.tyOf (st.canon x) = some ty
  | .write _ _ .effect _ | .through _ _ .effect _ => False
  | _ => True

/-- Where the versions of the reference parameters' referents follow the store
before an act on an edge of the frame's point, they follow it after the act,
whichever arrival it is taken into. An expression writes too, as an exchange
of two places and a move do, so this is of every act and not of a statement's
own write alone. -/
def FollowsAfter (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt))
    (s : StrandId) (f : Frame SourcePt) (act : Act (R.setting src)) : Prop :=
  ∀ st a held, OnEdge R src m prior s f [act] st a held →
    ∀ a1 out, ActsTaken (R.setting src) st [act] a a1 held out →
      (∀ v, held v → CoversUnder (R.setting src) st a v → versionsFollow (R.setting src) st v a = true) →
      ∀ v, out v → CoversUnder (R.setting src) (st.perform act) a1 v →
        versionsFollow (R.setting src) (st.perform act) v a1 = true

/-- The records of a change of the store that leaves `h` at the place `p`: of a
write, or of a consumption where it leaves nothing. -/
def changeRecords (p : Place) : Option Held → List RowEvent
  | some v => RowEvent.ofWrite { kind := .write, place := p } p v
  | none => [.access { kind := .consume, place := p } none]

/-- The row `start`, executed from the store `initial`, makes the change of the
store that leaves `h` at the place `p` next after the records `acc`, and leaves
the store `t`. Or it completed with the store `t`, and its strand owes the
consumption at `p` next (`RowReleases`). The row's access is of the act's kind:
a row that writes a place again where the act that consumed it is still to come
does not make that act. -/
def RowMakes {P : Type} (r : StrandReach) (start : Row P) (initial : Store) (acc : List RowEvent) (p : Place)
    (h : Option Held) (t : Store) : Prop :=
  (∃ row s x next, RowPrefix r start initial row s acc ∧ RowAdvance r row s x (changeRecords p h) next t) ∨
  RowReleases r start initial acc p ∧ h = none ∧ ∃ events c, execRow r start initial [] = .ok t events c

/-- Each reference the store `t` holds at a root of the state, `s` holds
there. -/
def KeepsReferences {σ : StateSetting} (st : State σ) (act : ActId) (s t : Store) : Prop :=
  ∀ r ∈ st.roots, ∀ h : Held, t.root? (.binding act r.1) = some h → h.targets.isNone = false →
    s.root? (.binding act r.1) = some h

/-- The writes of a row.

- `takes`: where the act names the place `p` and leaves `h` there, and the row,
  after the records `acc`, makes that change next or completed and left the
  release to its strand (`RowMakes`), the act
  is taken into the store with that change and every root's place as before it,
  the one a declaration makes among them, so the bindings after it are still
  where the row writes them. So the write is attributed to the
  function's row, and is apart from what another root reads (`PlaceApart`); a
  binding's place is fresh (`FreshPlacement`), whichever row makes it; and
  what the store then holds is typed (`StoreTyped`), as the value written has
  its place's type (`Act.WritesTyped`). Where the row makes that change
  (`RowMakes`), and its store has the references the arrival's has after it
  (`KeepsReferences`), the arrival has the validity its records leave
  (`ValidOn`).
- `follows`: the versions follow the store after each act that changes it
  (`Act.changesStore`). `FormsTakeActs` owes the same of the acts that do not. -/
structure WritesTake (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop where
  takes : ∀ s f strand, Ready m s f → m.strand? s = some strand →
    ∀ act st a held acc, InRow R src m prior s f acc [act] st a held → act.WritesTyped st →
    ∀ p h store, (∀ v, held v → CoversUnder (R.setting src) st a v →
        WrittenAt st v a p h act ∧ WriteStands st v a act) →
      (act.writes = true → ∃ t, RowMakes strand.reach (Code.rowAt (R.code src) f.point f.act) m.store acc p h t) →
      a.store.put p h = some store →
      ∃ a1 out, ActsTaken (R.setting src) st [act] a a1 held out ∧ a1.store = store ∧ a1.place = a.place ∧
        ∀ t, RowMakes strand.reach (Code.rowAt (R.code src) f.point f.act) m.store acc p h t →
          KeepsReferences (st.perform act) f.readAct t store →
          ValidOn m s f.readAct acc (changeRecords p h) st a (st.perform act) a1
  follows : ∀ s f, Ready m s f → ∀ act, act.changesStore = true → FollowsAfter R src m prior s f act

/-! ## What the ownership views say of the storage a row's acts reach -/

/-- What chapters 7 and 9 say of the storage the reference parameters of a running
frame lead to, at the machine that runs its row and at each arrival part of the way
along an edge from there. `fn` is chapter 9's function, `n` its node with the
answers `o`, `body` chapter 7's body, and `rt` the types of the roots of the store.

- `entered`: the machine's store holds, where the activation keeps what the parameter
  was passed, the reference the parameter held as the activation was entered.
- `positions`: a position of a parameter's regions, which the state reads of the
  entry arguments (`frozenIndex`), has the value of the symbol chapter 9's path has
  there.
- `evaluated`: each position of a parameter's row has a natural number as its value,
  and no region of the parameter has a position without one: a position is an argument
  of the call, or what a requirement reads through it, which held there.
- `referents`: what a parameter leads to has the type the parameter's type gives, or
  that of a word of a window's layout, which has no parts; and the values below
  it are whole.
- `placed`: an act writes at a place that has a type.
- `reached`: a write through a reference to storage of the parameter `d` lies under
  a path the node contributes to write at that parameter, which stands in the store
  before the write.
- `owned`: what is written through a reference is an owned value, since no reference
  refers to a place for another [TYPE-8].
- `rooted`: a state that an act declares a binding in has the parameters its
  observations read still, with their versions at entry (`State.formalsRooted`), as the
  formation of a write asks.
- `opened`: what the record of the activation has for the root of a state that an
  atomic statement opened is the state of an object.

`placed` and `reached` speak of acts, where chapter 9's `RowCovers` speaks of the
accesses of a row: that lists the write, but not the parameter it is made through.
-/
structure ParametersReach (R : Reader) (w : Witness R) (src : SourceProgram) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) (s : StrandId) (f : Frame SourcePt) (body : Body R.BodyTy)
    (fn : Fn R.BodyTy R.Clause) (b : BodyView R.BodyTy) (n : Nat) (o : OverlapAt R.BodyTy)
    (rt : Root → Option R.BodyTy) : Prop where
  entered : ∀ acts st a held, OnEdge R src m prior s f acts st a held → ∀ r d h, st.formal? r = some d →
    a.capture d = some h → m.store.root? (.binding f.act (entryName d.parameter)) = some h
  positions : ∀ acts st a held, OnEdge R src m prior s f acts st a held → ∀ r d, st.formal? r = some d →
    letI := R.bodyTypes src
    RegionReads.CoversRead fn.boundary o (RegionReads.positionTerms (R.setting src) d)
      (frozenIndex st a.entry (a.inputs d) d) (w.callVal m f)
  evaluated : ∀ acts st a held, OnEdge R src m prior s f acts st a held → ∀ r d, st.formal? r = some d →
    (∀ row ∈ d.rows, ∀ x ∈ row.positions, ∃ k : Nat, frozenIndex st a.entry (a.inputs d) d (.name x) = some (k : Int)) ∧
      ∀ region ∈ d.regions (R.setting src) (frozenIndex st a.entry (a.inputs d) d) false,
        ObservationStep.missing ∉ region
  referents : ∀ y t, (y, t, BindMode.ref) ∈ body.params → ∀ x, rootSel m.store f.act (.refParam y) = some x →
    ∃ u, (match x with
        | .one _ => t = u
        | .elems base _ => (R.cells src).elem t = some u ∧ ((R.cells src).entryView t = none → base.keyed = false)) ∧
      ∀ q ∈ x.places,
        (RowEdit.addressTy (R.cells src) m.store rt q = some u ∨
          ((R.cells src).primitive u || (R.cells src).handle u) = true) ∧
        ∀ c v val, q.covers c = true → RowEdit.addressTy (R.cells src) m.store rt c = some v →
          ownedAt m.store c = some val → ∃ k, fitsF (R.cells src) k v val [] = true
  placed : ∀ act st a held, OnEdge R src m prior s f [act] st a held → ∀ v, held v →
    CoversUnder (R.setting src) st a v → ∀ p h, WrittenAt st v a p h act →
      (RowEdit.addressTy (R.cells src) a.store rt p).isSome = true
  reached : ∀ ref path what ver st a held, OnEdge R src m prior s f [.through ref path what ver] st a held → ∀ v,
    held v → CoversUnder (R.setting src) st a v → ∀ t ∈ st.targetsOf st.nodes.length ref,
      t.selected v (evalAll (R.setting src) v st) = true → ∀ d, st.formal? t.root = some d → ∀ p,
        throughPlace (R.setting src) st v a.store ref t path = some p →
        ∃ y ∈ nodeContributes (R.functions src) b n, y.write = true ∧ y.path.root = .refParam d.parameter ∧
          o.stepwise y.path = true ∧
          ∃ l x X, o.resolve y.path = some l ∧ rootSel m.store f.act (.refParam d.parameter) = some x ∧
            (∀ k, StepR.measure k ∉ l.known.steps) ∧
            StandsFrom (R.cells src) (w.callVal m f) a.store x l.known.steps X ∧
            VariantsHeld (R.cells src) (w.callVal m f) a.store x l.known.steps ∧
            FitsAlong (R.cells src) (w.callVal m f) a.store (RegionReads.Shaped (R.cells src)) x l.known.steps ∧
            ∃ z ∈ X.places, z.covers p = true
  owned : ∀ ref path what ver st a held, OnEdge R src m prior s f [.through ref path what ver] st a held → ∀ v,
    held v → CoversUnder (R.setting src) st a v → ∀ p h, WrittenAt st v a p (some h) (.through ref path what ver) →
      ∃ x, h = .owned x
  rooted : ∀ y root x ver st a held, OnEdge R src m prior s f [.declare y root x ver] st a held →
    st.formalsRooted = true
  opened : ∀ w, R.recordsOf src (m :: prior) = some w → ∀ record, w.get (recordKey s f) = some record →
    ∀ r p, record.opened.lookup r = some p → ∃ o, p = { root := .state o, path := [] }

/-- `ParametersReach` holds at each running frame of an execution whose machines so
far are described, under one typing of the store's roots. The frames agree with
chapter 7's analysis (`FramesAgree`), and part L4's proofs relate the values the two
chapters and the state give a position. -/
def ParametersReachStorage : Prop :=
  FramesAgree → ∀ (R : Reader) (w : Witness R) (permits : HostPermits) (src : SourceProgram) (env : Env)
    (start : EntryStart) (received : start.Formed),
    DescribePremises w permits src env start received → RaceFreeRuns (R.started src start received) env →
      ∀ (m : Machine SourcePt) (prior : List (Machine SourcePt)), DescribedSoFar (R := R) src env start received m prior →
        ∀ s f, Ready m s f → ∀ i j, w.nodeOf f.point = some (i, j) →
          ∀ body fn b n o, (R.bodies src)[i]? = some body →
            viewAt (R.functions src) (R.nodeStates src) w.views i j = some (fn, b, n, o) →
              ∃ rt, ParametersReach R w src m prior s f body fn b n o rt

/-- The places a root's version stands for, each with its type: the root's own, or
where the root is a parameter's referent those the parameter's reference selects. -/
def rootPlaces {σ : StateSetting} (st : State σ) (a : ArrivalAt σ) (root : String) : List (Place × σ.Ty) :=
  match (st.rootVer root).bind st.tyOf with
  | none => []
  | some ty =>
    match st.formal? root with
    | none => ((a.place root).map fun p => (p, ty)).toList
    | some d => ((a.capture d).map (Held.typedPlaces ty)).getD []

/-- Where a write goes through a valid reference on an edge of a running frame, the
reference refers to values of its type, and steps of types lead to each place it holds
from one of the root its target names (`rootPlaces`). A parameter's referent the write
goes to holds values of its type before it. The target of a reference that a loop's
header saved says only that it lies somewhere below. -/
def WritesLed (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop :=
  ∀ s f, Ready m s f → ∀ ref path what ver st a held,
    OnEdge R src m prior s f [.through ref path what ver] st a held →
    ∀ v, held v → CoversUnder (R.setting src) st a v → referenceValid st a v ref = true →
      TemporaryResolves (R.setting src) st v a.store ref →
    ∀ t, (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll (R.setting src) v st)) = [t] →
    ∀ h rty, contentIn (evalAll (R.setting src) v st) (st.canon ref) = some h →
      (st.tyOf (st.canon ref)).bind (R.setting src).referent = some rty →
      ReferentThere (R.setting src) a.store rty h ∧
      (∀ x ∈ h.typedPlaces rty, ∃ u ∈ rootPlaces st a t.root, ∃ q, x.1 = u.1.below q ∧
        TypeLeads (R.setting src) (tagsAt a.store u.1) u.2 q x.2) ∧
      ∀ d c ty, st.formal? t.root = some d → a.capture d = some c → (st.rootVer t.root).bind st.tyOf = some ty →
        ReferentThere (R.setting src) a.store ty c

/-- `WritesLed` at each running frame of an execution whose machines so far are
described. The way to a reference's target is kept as `ReferencesSelect` keeps it. -/
def WrittenPlacesLed : Prop :=
  StepStaysCovered → AcceptedCodeFormed → EveryDescribed KeepsWays → ReferencesSelect → EveryDescribed WritesLed

def WritesTakeActs : Prop :=
  StepStaysCovered → AcceptedCodeFormed → EveryDescribed KeepsWays → ReferencesSelect → OthersAndAtomic →
    FramesAgree → ParametersReachStorage → WrittenPlacesLed → EveryDescribed WritesTake

/-! ## Where a parameter's referent is led to -/

/-- Below a parameter's referent, each step of the paths the acts `later` go to leads to
a place in its version where it leads to one in the store, the same, and to none where
it leads to none. A state's version of a referent agrees with the store at what the
contract names alone (`formalAgreement`), so a subscript can lead to a slot in the one
and to none in the other (`Fixtures/StoreWays.lean`). With no step a path leads to the
referent itself, which a run has none of. -/
def ledAlike (σ : StateSetting) (st : State σ) (v : SValuation) (a : ArrivalAt σ) (later : List (Act σ)) : Bool :=
  later.all fun act =>
    match act.place? with
    | some ⟨.root r, path⟩ => (st.formal? r).isNone || (List.range path.length).all fun n =>
        placeUnder σ st v r (path.take (n + 1)) ==
          (formalPlace σ st v a r (path.take (n + 1))).filter a.store.placeExists
    | _ => true

theorem ledAlike.place {σ : StateSetting} {st : State σ} {v : SValuation} {a : ArrivalAt σ} {later : List (Act σ)}
    (led : ledAlike σ st v a later = true) {act : Act σ} (mem : act ∈ later) {r : String} {path more : SPath}
    (goes : act.place? = some ⟨.root r, path ++ more⟩) (below : (st.formal? r).isSome = true) (steps : path ≠ []) :
    placeUnder σ st v r path = (formalPlace σ st v a r path).filter a.store.placeExists := by
  have each := List.all_eq_true.1 led act mem
  rw [goes] at each
  dsimp only at each
  have some_ : (st.formal? r).isNone = false := by
    cases h : st.formal? r with
    | none => rw [h] at below; cases below
    | some _ => rfl
  rw [some_, Bool.false_or] at each
  have long : 0 < path.length := List.length_pos_iff.2 steps
  have one := List.all_eq_true.1 each (path.length - 1)
    (List.mem_range.2 (by rw [List.length_append]; omega))
  rw [Nat.sub_add_cancel long, List.take_left] at one
  exact eq_of_beq one

/-- Along an edge of an activation, from the state before it and after some of its
acts, the acts still to come are led below a parameter's referent as the store leads
them (`ledAlike`). A program that is accepted has the bound of each subscript there
derived, and a derivation says nothing of a referent that the contract does not name:
where the bound is a requirement, the row need not read the referent [EFF-2], and what
keeps the version's length and tags is that the call was apart from what the contract
reads [EFF-5]. -/
def LeadsAlike (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop :=
  ∀ s act p (a : ArrivalAt (R.setting src)) inputs, R.Standing src m prior s act p a inputs →
    ∀ st acts pre post, (p, some st, acts) ∈ (R.symbolic src).transfers (R.derives src) →
      R.stateAt src p = some st → acts = pre ++ post →
    ∀ a1 out, ActsTaken (R.setting src) st pre a a1 inputs out →
    ∀ v, out v → CoversUnder (R.setting src) (st.applyAll pre) a1 v →
      ledAlike (R.setting src) (st.applyAll pre) v a1 post = true

/-- #2191. -/
def ReferentsLedAlike : Prop :=
  StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → EveryDescribed KeepsWays → ReferencesSelect →
    EveryDescribed LeadsAlike

/-! ## The key sets of a reference whose root the source knows -/

/-- Where the source knows the root a reference binding refers to (`ActReads.referent`), and
the binding is valid, the reference it holds depends on the key sets the root is reached
under and on no others (`rootKeys`): those of what a parameter was passed, and none for a
root no reference leads to. Such a binding refers to the whole of the root, by a chain of
references formed of whole places, none of which the source assigns again
(`referentWithin`), and a reference that a key set chose is of a part [PRE-1, REF-2]. The
acts form a reference below the root without the binding, and the row forms it through
the binding, with the key sets the binding holds.

It is said of a binding in scope, which has a version in the state: of any other name
neither the state nor the run says what is stored there. And it is said where the
parameter whose referent the root is holds a valid reference (`formalValid`), without
which `rootKeys` counts no key set. A run says of each binding by itself whether it is
valid (`ValidFrom`), not that where a copy is valid the parameter it was made from is. -/
def KeepsRootKeys (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop :=
  ∀ s act pt (a : ArrivalAt (R.setting src)) inputs, R.Standing src m prior s act (SPt.of pt) a inputs →
    ∀ st acts pre post, (SPt.of pt, some st, acts) ∈ (R.symbolic src).transfers (R.derives src) →
      R.stateAt src (SPt.of pt) = some st → acts = pre ++ post →
    ∀ a1 out, ActsTaken (R.setting src) st pre a a1 inputs out →
    ∀ v, out v → CoversUnder (R.setting src) (st.applyAll pre) a1 v →
    ∀ fn, (R.source src).fn? pt.fn = some fn → ∀ tree rd fuel q w,
      (tree, rd, fuel, q, w) ∈ rowReads (R.params src) (R.stateParams src) (R.source src) fn pt →
    ∀ r root p h, rd.referent r = some root → a1.place r = some p →
      (R.setting src).refValid a1.history p.root = true → a1.store.get? p = some h →
      ((st.applyAll pre).rootVer r).isSome = true → formalValid (st.applyAll pre) a1 root = true →
      h.selectors = rootKeys (st.applyAll pre) a1 root

/-- #2201, from what the states say of such a binding (`ReferentsKnown`, #2193). -/
def RootKeysKept : Prop :=
  StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → EveryDescribed KeepsWays → ReferencesSelect →
    ReferentsKnown → EveryDescribed KeepsRootKeys

/-- An expression that moves a binding or exchanges two places writes, and one
that reads through a reference reads at its target. A read has the type of its
root's version, which is the source's (`SourceRootsTyped`), and where the code
does not know the root, the type of the reference's referent, which is what the
store has there (`ReferentsTyped`). A subscript below a parameter's referent leads to
one slot in the version and in the store (`ReferentsLedAlike`). A reference formed below
one whose root the source knows has the key sets of that one (`KeepsRootKeys`). -/
def ExpressionsTakeActs : Prop :=
  StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → EveryDescribed KeepsWays → ReferencesSelect →
    ReferentsTyped → ReferentsLedAlike → EveryDescribed KeepsRootKeys → EveryDescribed WritesTake →
      OthersAndAtomic → EveryDescribed ExpressionsTake

/-! ## The forms of a statement -/

/-- The places a strand owes the release of. -/
def Strand.owedPlaces {P : Type} (st : Strand P) : List Place :=
  st.pending.filterMap fun
    | .release p _ => some p
    | _ => none

/-- The frame a strand goes on by, at the point it executes next: its running
frame, after the wait where it waits for contexts it started or for the host.
At the guard of an atomic statement it has not gone on yet. -/
def Strand.goesOn {P : Type} (st : Strand P) : Option (Frame P) :=
  match st.mode with
  | .run => st.frames.head?
  | .joining _ _ next => st.frames.head?.map fun f => { f with point := next }
  | .host _ _ _ next _ => st.frames.head?.map fun f => { f with point := next }
  | .atomic _ _ _ _ => none

/-- The acts `gone` at the end of an edge, by which roots leave scope one by
one, are taken from the arrival `a` in the state `st` to `b`. Each arrival they
pass, `a` and `b` among them, counts references as valid as the trace `t` does
with the ends of `ends` so far (`validAt`): the way may pass an invariant
statement between two of them. -/
inductive LeavesIn {σ : StateSetting} (act : ActId) (t : Array Event) (ends : List Root) :
    State σ → List (Act σ) → ArrivalAt σ → (SValuation → Prop) → ArrivalAt σ → (SValuation → Prop) → Prop
  | nil (st : State σ) (a : ArrivalAt σ) (prior : SValuation → Prop) :
      Reader.validAt st act t ends a = true → LeavesIn act t ends st [] a prior a prior
  | cons (st : State σ) (root : String) (gone : List (Act σ)) (a a' b : ArrivalAt σ)
      (prior mid out : SValuation → Prop) :
      Reader.validAt st act t ends a = true → ActsTaken σ st [.leave root] a a' prior mid →
      LeavesIn act t ends (st.perform (.leave root)) gone a' mid b out →
      LeavesIn act t ends st (.leave root :: gone) a prior b out

/-- The names of a started call's arguments stand, in the state `st` after the
acts of its edge, for the values the row gave the started function. An edge
that has an act settles them under each valuation `out` admits, whether or not
it covers the arrival (`FormsProof.value_everywhere`). -/
def Reader.StartGives (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (s : StrandId) (f : Frame SourcePt)
    (st : State (R.setting src)) (out : SValuation → Prop) : Prop :=
  ∀ strand store events entry args dest next rel, m.strand? s = some strand →
    execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] =
      .ok store events (.start entry args (some dest) next rel) →
    ∀ acts info, (SPt.of f.point, acts, info) ∈ (R.symbolic src).starts →
      ∀ y x h, (y, x) ∈ info.values → (y, h) ∈ args → ∀ v, out v →
        contentIn (evalAll (R.setting src) v st) (st.canon x) = some h

/-- Strand `s`, whose record a step leaves as `st1` in the machine `m1`, took an
edge from the point of its frame `f` to that of `g`: the acts of an edge that
makes no call are taken from the reading of the machine `m` before the step.
The edge ends with the acts `gone`, by which bindings leave scope. Those before
them leave the validity of the moment `t` and, at each ordinary root the state
there has, what the moment's store holds (`Reader.holdsAt`); the bindings that
leave change no store, so one comparison serves every arrival from there on.
Each of these has the validity with the ends of `ends` so far (`LeavesIn`).
`gone` is every such act at the
edge's end, since the way may pass an invariant statement between any two of
them. An earlier one is among `made`: a failed propagation ends the root that
holds its outcome before it constructs what it returns and consumes the owners
the return releases, and no statement stands between those acts. The leaving of
a root placed at an object's state is among `made` too: it is the completion of
an atomic statement, which is in the trace `t` and ends the references into the
state [SHARE-2], so the arrival before it need not agree with `t`.

What they leave, `b`, has each root where that reading has it, but for the
state of an atomic statement the edge enters, which is the state of the object
the strand holds. The store of `b` and that of `m1`, once the releases the
strand owes are done, hold the same wherever the state after the acts reads,
and the versions follow the second. Elsewhere they differ: the row fills or
empties a hidden slot, or makes an object or a context, and no act does. What
the hidden slots of the next point hold in `m1` is therefore said apart. The
run at the row has the arguments of the calls the activation started before
(`StartedHold`), and a row that starts one gives those of its own
(`StartGives`). -/
def Reader.EdgeTaken (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt))
    (s : StrandId) (f g : Frame SourcePt) (m1 : Machine SourcePt) (st1 : Strand SourcePt) (t : MomentView)
    (ends : List Root) : Prop :=
  ∃ fn e st0 inputs made gone a mid b out, (R.source src).fn? f.point.fn = some fn ∧
    e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point ∧
    e.dst = g.point ∧ e.call = none ∧ e.exit = none ∧
    R.stateAt src (SPt.of f.point) = some st0 ∧
    R.Standing src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs ∧
    R.StartedHold src (m :: prior) s f inputs ∧ R.StartGives src m s f (st0.applyAll e.acts) out ∧
    e.acts = made ++ gone ∧
    ActsTaken (R.setting src) st0 made (R.reading src m prior s f) a inputs mid ∧
    (∀ root, made.getLast? = some (.leave root) → ∃ o, a.place root = some { root := .state o, path := [] }) ∧
    (∀ root, .leave root ∈ gone → ∀ o, a.place root ≠ some { root := .state o, path := [] }) ∧
    Reader.holdsAt (st0.applyAll made) t.store a = true ∧
    LeavesIn g.readAct t.trace ends (st0.applyAll made) gone a mid b out ∧
    (∀ r, e.opens.any (·.1 == r) = false → b.place r = (R.reading src m prior s f).place r) ∧
    (∀ r ∈ e.opens, ∃ o ∈ st1.holding, b.place r.1 = some { root := .state o, path := [] }) ∧
    ∀ v, out v → CoversUnder (R.setting src) (st0.applyAll e.acts) b v →
      let b1 := { b with store := m1.store.emptied st1.owedPlaces }
      Untouched (R.setting src) (st0.applyAll e.acts) v b b1 ∧
        versionsFollow (R.setting src) (st0.applyAll e.acts) v b1 = true ∧
        slotsAgree (R.setting src) (st0.applyAll e.acts) v b1 g.readAct
          (hiddenSlots (R.params src) (R.source src) (R.symbolic src) (Code.rowAt (R.code src) g.point g.act) g.point
            g.readAct) = true

/-- What one step of a strand is of the edges of its point, but for a call.

- `goes`: a row at a point that makes no call, after which the strand goes on
  in the same activation, took an edge to the point it goes on at. Of a row
  that ends scopes or leaves releases, the arrivals agree with
  `Reader.leftView`, and of any other with the machine after the step.
- `enters`: a strand that waits at the guard of an atomic statement and whose
  step lets it into the block took the edge into it, from the reading of the
  machine that tested the guard.
- `ends`, `stops`: as in `FormsTake`; each speaks of one step already. -/
structure StepsTakeEdges (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop where
  goes : R.Described src env start (m :: prior) → ∀ s f, Ready m s f → ¬ PassesCall (R.symbolic src) (SPt.of f.point) →
    ∀ m1 st1 g, stepBy (R.code src) env m s = some m1 → NoneTaken m1 → m1.strand? s = some st1 →
      st1.goesOn = some g → g.act = f.act →
      ∀ strand store events c, m.strand? s = some strand →
        execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events c →
        match c with
        | .scopeExit names rel _ =>
          let gone := names.map (Root.binding f.act)
          R.EdgeTaken src m prior s f g m1 st1 (R.leftView src m s g strand.reach store events gone rel) gone
        | _ => R.EdgeTaken src m prior s f g m1 st1 m1.view []
  enters : R.Described src env start (m :: prior) → ∀ s f st callers o header seen next, m.strand? s = some st →
    st.pending = [] → st.mode = .atomic o header seen next → st.frames = f :: callers →
    ∀ m1 st1 g, stepBy (R.code src) env m s = some m1 → m1.strand? s = some st1 → st1.goesOn = some g →
      R.EdgeTaken src m prior s f g m1 st1 m1.view []
  ends : R.Described src env start (m :: prior) → ∀ s f st, Ready m s f → m.strand? s = some st →
    f.point.returnsMember = false → ¬ PassesCall (R.symbolic src) (SPt.of f.point) →
    ∀ store events rs,
      execRow st.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events (.ret rs) →
      R.EndsAt src m prior s f rs (m.afterRow s store events)
  stops : R.Described src env start (m :: prior) → ∀ s why, stepStrand (R.code src) env m s = .stop (.stuck why) →
    stuckOwner why = some .operations → R.SiteReached src

/-- `FormsTake.arrives` alone: an arrival after a point that makes no call is
reached from a run there, at the reading of the machine that ran the row
(`Reader.Begins`). -/
def ArrivalsReached (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop :=
  ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f → ∀ p, R.lastPoint src prior s f = some p →
    p.returnsMember = false → ¬ PassesCall (R.symbolic src) (SPt.of p) → R.ReachedFrom src m prior s f (SPt.of p)

/-- Each form of a statement's row is its walks and writes in an order its
edge's acts allow, among them the forms whose row consumes first; and each
return and failed propagation is at its end. Its proof gives the parts before
it which records the row made by an act (`InRow`), that it came to the walk or
the write (`RowPrefix`, `RowWrites`) or left the release (`RowReleases`), that
the arrival has the complete values the row can read at a walk
(`KeepsComplete`), and that the versions follow the store after an act that
does not change it (`FollowsAfter`). -/
def FormsReachEdges : Prop :=
  StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → EveryDescribed KeepsWays → ReferencesSelect →
    ReferentsTyped → ReferentsLedAlike → EveryDescribed KeepsRootKeys → EveryDescribed WritesTake →
      ExpressionsTakeActs → OthersAndAtomic →
      EveryDescribed StepsTakeEdges

/-- From the step that executed a row to the strand's next arrival, the
releases it owes, its wait and the steps of other sources leave what its edge's
acts left, wherever the state at the next point reads; and the way to that point
passes the joins, headers and invariant statements between, its arrivals agreeing
with the moment (`Moment`). -/
def EdgesReachArrivals : Prop :=
  StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → EveryDescribed KeepsWays → ReferencesSelect →
    ReferentsTyped → ReferentsLedAlike → EveryDescribed KeepsRootKeys → EveryDescribed WritesTake →
      ExpressionsTakeActs → OthersAndAtomic →
      FormsReachEdges → EveryDescribed ArrivalsReached

/-- Each form of a statement's row takes the acts of its edge, to its next
arrival or its end. `FormsReachEdges` and `EdgesReachArrivals` give it. -/
def FormsTakeActs : Prop :=
  StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → EveryDescribed KeepsWays → ReferencesSelect →
    ReferentsTyped → ReferentsLedAlike → EveryDescribed KeepsRootKeys → EveryDescribed WritesTake →
      ExpressionsTakeActs → OthersAndAtomic →
      EveryDescribed FormsTake

end Kernel
