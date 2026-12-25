import Whitefoot.DescribeStatements

/-!
# The parts of `RowTakesActs` (part L8)

A row executes a statement by walks, each of an expression, a place or a
guard, and by writes; the acts of its edge do the same (`exprActs`,
`placeActs`). `research/investigations/spec-redesign/LEAN-L8/1881.md` compares
the two orders form by form, and `LEAN-L8/1911.md` says how each part is to be
proved.

- `ExpressionsTakeActs` (#1998): one walk, from an arrival part of the way
  along an edge, and the walk of a call's arguments.
- `ReferencesSelect` (`DescribeStatements.lean`, #2009): one reference.
- `WritesTakeActs` (#2010): one write of the function's own, and that the
  versions still follow the store after an act that changes it.
- `FormsTakeActs` (#2000): each form of a statement, from those before it. It
  finds which write, release or walk of the row an act is (`RowWrites`,
  `RowReleases`, `RowPrefix`),
  that the arrival has the complete values the row can read (`KeepsComplete`),
  and that the acts so far keep the references valid that the row does
  (`InRow`).
- `SelectedReadsAvailable` (#2001): what the clauses read, from
  `ReferencesSelect`.

`DescribeProof/Rows.lean` proves that they give `RowTakesActs` and
`ClauseReadsAvailable`. A walk and a write are stated apart from the
statement's form, so no part but `FormsTakeActs` speaks of forms.
-/

namespace Kernel

/-! ## A walk of a row -/

/-- How a walk ends: it gives a value, with the store and the events by then,
or the row stops in it. -/
inductive WalkEnd (α : Type) where
  | gives (store : Store) (events : List RowEvent) (x : α)
  | stops (why : String)

/-- A part `W` of a row, which goes on with the value it finds, ends as `e`
says from the store `s`, whatever the row does after it. -/
def Walks {α Q : Type} (r : StrandReach) (s : Store) (W : (α → Row Q) → Row Q) : WalkEnd α → Prop
  | .gives s' events x => ∀ k acc, execRow r (W k) s acc = execRow r (k x) s' (acc ++ events)
  | .stops why => ∀ k acc, execRow r (W k) s acc = .stuck why

/-- The same of a guard's test, which writes nothing [SHARE-3]. -/
def TestWalks {α : Type} (holding : List ObjId) (s : Store) (W : (α → Row Bool) → Row Bool) : WalkEnd α → Prop
  | .gives s' _ x => s' = s ∧
      ∀ k acc, ∃ acc', evalTest holding (rowTest (W k)) s acc = evalTest holding (rowTest (k x)) s acc'
  | .stops why => ∀ k acc, evalTest holding (rowTest (W k)) s acc = .error why

section Taken

variable {σ : StateSetting}

/-- The acts of a walk, from the arrival `a` in the state `st`, are what the
walk's end says. A walk that gives a value takes them all, in the store the
walk left, and `says` holds of the value. A walk that stops for a reason of an
operation's takes the acts before a site that is undefined, and asks nothing of
the acts after it; the site is an act of the walk, or the act after the walk
that uses the place it was to find (`target`). -/
def WalkTaken {α : Type} (st : State σ) (acts : List (Act σ)) (a : ArrivalAt σ) (held : SValuation → Prop)
    (says : ArrivalAt σ → SValuation → α → Prop) (target : List ActPath) : WalkEnd α → Prop
  | .gives store _ x => ∃ a1 out, ActsTaken σ st acts a a1 held out ∧ a1.store = store ∧
      ∀ v, out v → CoversUnder σ (st.applyAll acts) a1 v → says a1 v x
  | .stops why => stuckOwner why = some .operations →
      (∃ pre rest act post a1 out, acts = pre ++ rest ++ act :: post ∧ ActsTaken σ st pre a a1 held out ∧
        ∀ v, out v → CoversUnder σ (st.applyAll pre) a1 v → UndefinedBefore σ (st.applyAll pre) v rest act) ∨
      ∃ pre rest a1 out, acts = pre ++ rest ∧ ActsTaken σ st pre a a1 held out ∧ target ≠ [] ∧
        ∀ v, out v → CoversUnder σ (st.applyAll pre) a1 v →
          ∀ act p, p ∈ target → act.place? = some p →
            UndefinedBefore σ (st.applyAll pre) v rest act

/-- The paths by which an act can use a place: below its root, and through the
reference it is reached by. -/
def PlaceAt.paths (q : PlaceAt) : List ActPath :=
  (q.root.map fun r => ⟨.root r, q.path⟩).toList ++ (q.through.map fun ref => ⟨.through ref, q.path⟩).toList

/-- A place as the acts reach it is the storage `p`: the root's path selects
it, and so does the one target the reference has, whichever the code knows. -/
def PlaceAt.Is (q : PlaceAt) (st : State σ) (a : ArrivalAt σ) (v : SValuation) (p : Place) : Prop :=
  (∀ r, q.root = some r → placeUnder σ st v r q.path = some p) ∧
    ∀ ref, q.through = some ref → ∃ t,
      (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t] ∧
        throughPlace σ st v a.store ref t q.path = some p

/-- What the walks of a statement read names by, as `symEdgesOf` gives it to
the edges: the statement's own trees and the reads of the point; the trees
over held values, where the statement or an expression of its result list moves
a part; and an atomic statement's guard, which reads the binding of its
block. -/
def rowReads (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) (pt : SourcePt) :
    List (Tree × ActReads σ × Nat) :=
  match stmtAt f.body pt.pos with
  | none => []
  | some s0 =>
    let s := s0.stmt
    let fuel := s.tokens.length * 4 + 8
    let rd : ActReads σ :=
      { names := scopeAt f pt.pos, referent := referentAt f pt.pos, place := referentPlaceAt f pt.pos,
        litTy := sp.litTy, exprTy := sp.exprTy f pt.pos, measure := measured? prm src }
    let moves := (partMove? rd.names s).toList ++
      (s.kids.filter (·.prod == "expr")).filterMap fun e => partMove? rd.names (.node "return_stmt" [e])
    (s, rd, fuel) ::
      (moves.map fun m =>
        (m.stmt, { rd with names := m.names pt.pos ++ rd.names, exprTy := fun e => rd.exprTy (m.written fuel e) }, fuel)) ++
      (atomicTargets s).map fun (x, _) =>
        let binder := binderName x (pt.pos ++ [0])
        let state := referentName binder
        (s, { rd with
          names := (x, binder) :: rd.names, referent := fun r => if r == binder then some state else rd.referent r,
          place := fun r => if r == binder then some { root := state } else rd.place r,
          exprTy := sp.exprTy f (pt.pos ++ [0, 0]) }, fuel)

/-- An expression a row of the statement `s` walks: one the statement writes,
the place a `match` dispatches on, or a call that stands alone. -/
def WalkedIn (s e : Tree) : Prop :=
  e ∈ s.own ∨ ∃ c ∈ s.own, e = dispatchedExpr c ∨ e = .node "expr" [c]

end Taken

/-! ## Part of the way along an edge -/

/-- The arrival `a`, in the state `st`, is part of the way along an edge from
the point of frame `f`, `acts` being what the edge does next: the acts before
them are taken from the reading of the newest machine. -/
def OnEdge (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt)) (s : StrandId)
    (f : Frame SourcePt) (acts : List (Act (R.setting src))) (st : State (R.setting src))
    (a : ArrivalAt (R.setting src)) (held : SValuation → Prop) : Prop :=
  ∃ st0 before after inputs,
    (SPt.of f.point, some st0, before ++ acts ++ after) ∈ (R.symbolic src).transfers (R.derives src) ∧
      R.stateAt src (SPt.of f.point) = some st0 ∧ st = st0.applyAll before ∧
      R.Standing src m prior s f.act (SPt.of f.point) (R.reading src m prior s f) inputs ∧
      ActsTaken (R.setting src) st0 before (R.reading src m prior s f) a inputs held

/-- Whether each reference of the state's roots that is valid after the trace
`t` is valid at the arrival. -/
def keepsValid {σ : StateSetting} (st : State σ) (act : ActId) (t : Array Event) (a : ArrivalAt σ) : Bool :=
  st.roots.all fun r => !Kernel.refValid t (.binding act r.1) || σ.refValid a.history (.binding act r.1)

/-- The strand's row, which made the records `acc` so far, stands at the
arrival `a` on an edge from the point of its frame (`OnEdge`): each reference
of the state's roots that is valid after those records is valid there [REF-2].
Without it the acts may be taken into an arrival under which no reference is
valid, where a walk's reads through one could not be taken. Where the row left
releases of owners that stay in scope, which the last acts make, the records
before each of these acts have those before it too (`RowReleases`).

The other direction does not hold part of the way: a row that consumes first
has ended a reference that the acts, which consume last, have not. The acts
that read then read what the row read before it. -/
def InRow (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt)) (s : StrandId)
    (f : Frame SourcePt) (acc : List RowEvent) (acts : List (Act (R.setting src))) (st : State (R.setting src))
    (a : ArrivalAt (R.setting src)) (held : SValuation → Prop) : Prop :=
  OnEdge R src m prior s f acts st a held ∧
    keepsValid st f.act (m.emit s (acc.map RowEvent.toEvKind)).trace a = true

/-! ## The complete values of two stores -/

mutual
/-- Whether a value has every part, no part of it consumed. A map's entry that
was consumed has a cell with no payload (`Sparse`). -/
def Owned.complete : Owned → Bool
  | .agg _ _ ps => Parts.complete ps
  | .keyed s => Sparse.complete s
  | _ => true

def Parts.complete : Parts → Bool
  | .nil => true
  | .vacant _ => false
  | .full v r => Owned.complete v && Parts.complete r

def Sparse.complete : Sparse → Bool
  | .nil => true
  | .cell _ ps r => (ps.length != 0 && Parts.complete ps) && Sparse.complete r
end

/-- The same of what a place holds. A reference has no parts. -/
def Held.complete : Held → Bool
  | .owned v => v.complete
  | _ => true

/-- Each complete value the store `s` holds at a place, `t` holds there. The
other direction is not said: `s` may lack what a row has consumed and an act
has not (`DescribeProof/Complete.lean`). -/
def KeepsComplete (s t : Store) : Prop := ∀ p h, s.get? p = some h → h.complete = true → t.get? p = some h

/-! ## Evaluation (#1998) -/

/-- Each walk takes its acts. A walk of a strand's row is one the row came to
stand before, with the records `acc` (`RowPrefix`), and the complete values the
row can read there are in the arrival's store (`KeepsComplete`). Otherwise the
row could stop at an index whose value in the arrival is another, and the walk
from the arrival go on to a reference the row never reads.

- `values`: an expression that enters no function, whose value the name
  `exprActs` gives it has.
- `places`: a place, found where the store has one there.
- `guards`: the guard of an atomic statement, tested under the object it
  takes, in the store the acts before it leave. They begin at the machine that
  tests it, whose row has bound the statement's reference already: the act
  that binds it puts there what is there, so the two stores hold the same at
  every root, though not as one list (`Fixtures/RowActsInstances.lean`). The
  test is not part of a row, so its records are none.
- `calls`: a call's arguments (`CallsTake`). -/
structure ExpressionsTake (R : Reader) (src : SourceProgram) (env : Env) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop where
  values : ∀ s f strand, Ready m s f → m.strand? s = some strand →
    ∀ fn, (R.source src).fn? f.point.fn = some fn →
    ∀ tree rd fuel, (tree, rd, fuel) ∈ rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point →
    ∀ e, WalkedIn tree e → ∀ name acts x,
      exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel name e = some (acts, x) →
    ∀ st a held acc, InRow R src m prior s f acc acts st a held →
    (∃ k s0, RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
      (withExpr (R.params src) (R.source src) f.act rd.names fuel e k) s0 acc ∧ KeepsComplete s0 a.store) →
    ∀ fin : WalkEnd Held, Walks (Q := SourcePt) strand.reach a.store
        (withExpr (R.params src) (R.source src) f.act rd.names fuel e) fin →
      WalkTaken st acts a held (fun _ v h =>
        contentIn (evalAll (R.setting src) v (st.applyAll acts)) ((st.applyAll acts).canon x) = some h) [] fin
  places : ∀ s f strand, Ready m s f → m.strand? s = some strand →
    ∀ fn, (R.source src).fn? f.point.fn = some fn →
    ∀ tree rd fuel, (tree, rd, fuel) ∈ rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point →
    ∀ p ∈ tree.own, p.prod = "place" → ∀ name acts q, placeActs rd name fuel p = some (acts, q) →
    ∀ st a held acc, InRow R src m prior s f acc acts st a held →
    (∃ k s0, RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
      (withPlace (R.params src) (R.source src) f.act rd.names fuel p k) s0 acc ∧ KeepsComplete s0 a.store) →
    ∀ fin : WalkEnd Place, Walks (Q := SourcePt) strand.reach a.store
        (withPlace (R.params src) (R.source src) f.act rd.names fuel p) fin →
      WalkTaken st acts a held (fun a1 v place => a1.store.placeExists place = true →
        q.Is (st.applyAll acts) a1 v place) q.paths fin
  guards : ∀ s f strand callers o header seen next, m.strand? s = some strand → strand.pending = [] →
    strand.mode = .atomic o header seen next → strand.frames = f :: callers →
    ∀ fn, (R.source src).fn? f.point.fn = some fn →
    ∀ tree rd fuel, (tree, rd, fuel) ∈ rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point →
    ∀ g, atomicGuard? tree = some g → ∀ name acts x,
      exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel name g = some (acts, x) →
    ∀ st a held, InRow R src m prior s f [] acts st a held →
    ∀ fin : WalkEnd Held, TestWalks [o] a.store
        (withExpr (R.params src) (R.source src) f.act rd.names fuel g) fin →
      WalkTaken st acts a held (fun _ v h =>
        contentIn (evalAll (R.setting src) v (st.applyAll acts)) ((st.applyAll acts).canon x) = some h) [] fin
  calls : CallsTake R src env m prior

/-! ## Writes (#2010) -/

/-- The place and the content of one write of the function's own, or of the
binding a declaration makes, as the act gives them. -/
def WrittenAt {σ : StateSetting} (st : State σ) (v : SValuation) (a : ArrivalAt σ) (p : Place) (h : Option Held) :
    Act σ → Prop
  | .write root path w _ => placeUnder σ st v root path = some p ∧ WriteGives st (evalAll σ v st) h w
  | .through ref path w _ =>
    (∃ t, (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t] ∧
      throughPlace σ st v a.store ref t path = some p) ∧ WriteGives st (evalAll σ v st) h w
  | .declare _ root x _ => a.place root = some p ∧ h = contentIn (evalAll σ v st) (st.canon x)
  | _ => False

/-- Whether an act is a write of the function's own, at a place or through a
reference. -/
def Act.writes {σ : StateSetting} : Act σ → Bool
  | .write .. | .through .. => true
  | _ => false

/-- Whether an act changes the store: a write, or a binding's coming to exist. -/
def Act.changesStore {σ : StateSetting} : Act σ → Bool
  | .write .. | .through .. | .declare .. => true
  | _ => false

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

/-- The writes of a row.

- `takes`: where the row, after the records `acc`, writes or consumes at the
  place `p` the act names (`RowWrites`), or completed and left its release to
  the strand (`RowReleases`), and the act leaves `h` there, the act
  is taken into the store with that change and every root's place as before it,
  the one a declaration makes among them, so the bindings after it are still
  where the row writes them. So the write is attributed to the
  function's row, and is apart from what another root reads (`PlaceApart`); a
  binding's place is fresh (`FreshPlacement`), whichever row makes it; and
  what the store then holds is typed (`StoreTyped`).
- `follows`: the versions follow the store after each act that changes it.
  `FormsTakeActs` owes the same of the acts that do not. -/
structure WritesTake (R : Reader) (src : SourceProgram) (_ : Env) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop where
  takes : ∀ s f strand, Ready m s f → m.strand? s = some strand →
    ∀ act st a held acc, InRow R src m prior s f acc [act] st a held →
    ∀ p h store, (∀ v, held v → CoversUnder (R.setting src) st a v → WrittenAt st v a p h act) →
      (act.writes = true →
        RowWrites strand.reach (Code.rowAt (R.code src) f.point f.act) m.store acc p ∨
          RowReleases strand.reach (Code.rowAt (R.code src) f.point f.act) m.store acc p) →
      a.store.put p h = some store →
      ∃ a1 out, ActsTaken (R.setting src) st [act] a a1 held out ∧ a1.store = store ∧ a1.place = a.place
  follows : ∀ s f, Ready m s f → ∀ act, act.changesStore = true → FollowsAfter R src m prior s f act

def WritesTakeActs : Prop :=
  StepStaysCovered → AcceptedCodeFormed → ReferencesSelect → OthersAndAtomic → EveryDescribed WritesTake

/-- An expression that moves a binding or exchanges two places writes, and one
that reads through a reference reads at its target. -/
def ExpressionsTakeActs : Prop :=
  StepStaysCovered → AcceptedCodeFormed → ReferencesSelect → WritesTakeActs → OthersAndAtomic →
    EveryDescribed ExpressionsTake

/-! ## The forms of a statement (#2000) -/

/-- Each form of a statement's row is its walks and writes in an order its
edge's acts allow, among them the forms whose row consumes first; each return
and failed propagation is at its end; and what other sources do while the
strand waits leaves the arrival what the acts start from. Its proof gives the
parts before it which records the row made by an act (`InRow`), that it came
to the walk or the write (`RowPrefix`, `RowWrites`) or left the release
(`RowReleases`), that the arrival has the
complete values the row can read at a walk (`KeepsComplete`), and that the versions
follow the store after an act that does not change it (`FollowsAfter`). -/
def FormsTakeActs : Prop :=
  StepStaysCovered → AcceptedCodeFormed → ReferencesSelect → WritesTakeActs → ExpressionsTakeActs →
    OthersAndAtomic → EveryDescribed FormsTake

/-! ## The reads of the clauses (#2001) -/

/-- What the clauses read is there, each reference among it having the one
target it selects. -/
def SelectedReadsAvailable : Prop := ReferencesSelect → ClauseReadsAvailable

end Kernel
