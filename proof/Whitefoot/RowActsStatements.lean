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
- `ReferencesSelect` (`DescribeStatements.lean`) and `WritesTakeActs` (#1999):
  one reference, and one write of the function's own.
- `FormsTakeActs`: each form of a statement, from the two before it. It is cut
  after the step that executes the row. `FormsReachEdges` says that the step
  takes the acts of an edge, and `EdgesReachArrivals` that the machine at the
  next arrival is what they leave. `LEAN-L8/1911.md` says why it is cut there.
- `SelectedReadsAvailable` (#2001): what the clauses read, from
  `ReferencesSelect`.

`DescribeProof/Rows.lean` proves that they give `RowTakesActs` and
`ClauseReadsAvailable`, and `FormsTakeActs` from its two halves. A walk and a write are stated apart from the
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

/-- The strand's row stands at the arrival `a`, in the state `st`, on an edge
from the point of its frame `f`, `acts` being what the edge does next: the
acts before them are taken from the reading of the newest machine. -/
def InRow (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt)) (s : StrandId)
    (f : Frame SourcePt) (acts : List (Act (R.setting src))) (st : State (R.setting src))
    (a : ArrivalAt (R.setting src)) (held : SValuation → Prop) : Prop :=
  ∃ st0 before after inputs,
    (SPt.of f.point, some st0, before ++ acts ++ after) ∈ (R.symbolic src).transfers (R.derives src) ∧
      R.stateAt src (SPt.of f.point) = some st0 ∧ st = st0.applyAll before ∧
      R.Standing src m prior s f.act (SPt.of f.point) (R.reading src m prior s f) inputs ∧
      ActsTaken (R.setting src) st0 before (R.reading src m prior s f) a inputs held

/-! ## Evaluation (#1998) -/

/-- Each walk takes its acts.

- `values`: an expression that enters no function, whose value the name
  `exprActs` gives it has.
- `places`: a place, found where the store has one there.
- `guards`: the guard of an atomic statement, tested under the object it
  takes, in the store the acts before it leave. They begin at the machine that
  tests it, whose row has bound the statement's reference already: the act
  that binds it puts there what is there, so the two stores hold the same at
  every root, though not as one list (`Fixtures/RowActsInstances.lean`).
- `calls`: a call's arguments (`CallsTake`). -/
structure ExpressionsTake (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop where
  values : ∀ s f strand, Ready m s f → m.strand? s = some strand →
    ∀ fn, (R.source src).fn? f.point.fn = some fn →
    ∀ tree rd fuel, (tree, rd, fuel) ∈ rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point →
    ∀ e, WalkedIn tree e → ∀ name acts x,
      exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel name e = some (acts, x) →
    ∀ st a held, InRow R src m prior s f acts st a held →
    ∀ fin : WalkEnd Held, Walks (Q := SourcePt) strand.reach a.store
        (withExpr (R.params src) (R.source src) f.act rd.names fuel e) fin →
      WalkTaken st acts a held (fun _ v h =>
        contentIn (evalAll (R.setting src) v (st.applyAll acts)) ((st.applyAll acts).canon x) = some h) [] fin
  places : ∀ s f strand, Ready m s f → m.strand? s = some strand →
    ∀ fn, (R.source src).fn? f.point.fn = some fn →
    ∀ tree rd fuel, (tree, rd, fuel) ∈ rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point →
    ∀ p ∈ tree.own, p.prod = "place" → ∀ name acts q, placeActs rd name fuel p = some (acts, q) →
    ∀ st a held, InRow R src m prior s f acts st a held →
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
    ∀ st a held, InRow R src m prior s f acts st a held →
    ∀ fin : WalkEnd Held, TestWalks [o] a.store
        (withExpr (R.params src) (R.source src) f.act rd.names fuel g) fin →
      WalkTaken st acts a held (fun _ v h =>
        contentIn (evalAll (R.setting src) v (st.applyAll acts)) ((st.applyAll acts).canon x) = some h) [] fin
  calls : CallsTake R src env start m prior

/-! ## Writes (#1999) -/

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

/-- One write of the function's own is taken: where the row writes `h` at the
place `p` the act names, the act is taken into the store the row leaves. So
the write is attributed to the function's row, and is apart from what another
root reads (`PlaceApart`); a binding's place is fresh (`FreshPlacement`); what
the store then holds is typed (`StoreTyped`); and the versions of the
reference parameters' referents still follow the store. -/
def WritesTake (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop :=
  ∀ s f, Ready m s f → ∀ act st a held, InRow R src m prior s f [act] st a held →
    ∀ p h store, (∀ v, held v → CoversUnder (R.setting src) st a v → WrittenAt st v a p h act) →
      a.store.put p h = some store →
      ∃ a1 out, ActsTaken (R.setting src) st [act] a a1 held out ∧ a1.store = store ∧
        ((∀ v, held v → CoversUnder (R.setting src) st a v → versionsFollow (R.setting src) st v a = true) →
          ∀ v, out v → CoversUnder (R.setting src) (st.perform act) a1 v →
            versionsFollow (R.setting src) (st.perform act) v a1 = true)

def WritesTakeActs : Prop :=
  StepStaysCovered → AcceptedCodeFormed → ReferencesSelect → OthersAndAtomic → EveryDescribed WritesTake

/-- An expression that moves a binding or exchanges two places writes, and one
that reads through a reference reads at its target. -/
def ExpressionsTakeActs : Prop :=
  StepStaysCovered → AcceptedCodeFormed → ReferencesSelect → WritesTakeActs → OthersAndAtomic →
    EveryDescribed ExpressionsTake

/-! ## The forms of a statement -/

/-- The places a strand owes the release of. -/
def Strand.owedPlaces {P : Type} (st : Strand P) : List Place :=
  st.pending.filterMap fun
    | .release p _ => some p
    | _ => none

/-- The store with each of these places emptied, where it can be: what a
machine holds once the releases of them are done. -/
def Store.emptied (s : Store) (ps : List Place) : Store :=
  ps.foldl (fun s p => (s.put p none).getD s) s

/-- The frame a strand goes on by, at the point it executes next: its running
frame, after the wait where it waits for contexts it started or for the host.
At the guard of an atomic statement it has not gone on yet. -/
def Strand.goesOn {P : Type} (st : Strand P) : Option (Frame P) :=
  match st.mode with
  | .run => st.frames.head?
  | .joining _ _ next => st.frames.head?.map fun f => { f with point := next }
  | .host _ _ _ next _ => st.frames.head?.map fun f => { f with point := next }
  | .atomic _ _ _ _ => none

/-- Strand `s`, whose record a step leaves as `st1` in the machine `m1`, took an
edge from the point of its frame `f` to that of `g`: the acts of an edge that
makes no call are taken from the reading of the machine `m` before the step.

What they leave, `b`, has each root where that reading has it, but for the
state of an atomic statement the edge enters, which is the state of the object
the strand holds. The store of `b` and that of `m1`, once the releases the
strand owes are done, hold the same wherever the state after the acts reads,
and the versions follow the second. Elsewhere they differ: the row fills or
empties a hidden slot, or makes an object or a context, and no act does. What
the hidden slots of the next point hold in `m1` is therefore said apart. -/
def Reader.EdgeTaken (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt))
    (s : StrandId) (f g : Frame SourcePt) (m1 : Machine SourcePt) (st1 : Strand SourcePt) : Prop :=
  ∃ fn e st0 inputs b out, (R.source src).fn? f.point.fn = some fn ∧
    e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point ∧
    e.dst = g.point ∧ e.call = none ∧ e.exit = none ∧
    R.stateAt src (SPt.of f.point) = some st0 ∧
    R.Standing src m prior s f.act (SPt.of f.point) (R.reading src m prior s f) inputs ∧
    ActsTaken (R.setting src) st0 e.acts (R.reading src m prior s f) b inputs out ∧
    (∀ r, e.opens.any (·.1 == r) = false → b.place r = (R.reading src m prior s f).place r) ∧
    (∀ r ∈ e.opens, ∃ o ∈ st1.holding, b.place r.1 = some { root := .state o, path := [] }) ∧
    ∀ v, out v → CoversUnder (R.setting src) (st0.applyAll e.acts) b v →
      let b1 := { b with store := m1.store.emptied st1.owedPlaces }
      Untouched (R.setting src) (st0.applyAll e.acts) v b b1 ∧
        versionsFollow (R.setting src) (st0.applyAll e.acts) v b1 = true ∧
        slotsAgree (R.setting src) (st0.applyAll e.acts) v b1 g.act
          (hiddenSlots (R.params src) (R.source src) (R.symbolic src) (Code.rowAt (R.code src) g.point g.act) g.point
            g.act) = true

/-- What one step of a strand is of the edges of its point, but for a call.

- `goes`: a row at a point that makes no call, after which the strand goes on
  in the same activation, took an edge to the point it goes on at.
- `enters`: a strand that waits at the guard of an atomic statement and whose
  step lets it into the block took the edge into it, from the reading of the
  machine that tested the guard.
- `ends`, `stops`: as in `FormsTake`; each speaks of one step already. -/
structure StepsTakeEdges (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop where
  goes : R.Described src env start (m :: prior) → ∀ s f, Ready m s f → ¬ PassesCall (R.symbolic src) (SPt.of f.point) →
    ∀ m1 st1 g, stepBy (R.code src) env m s = some m1 → NoMember m1 → m1.strand? s = some st1 →
      st1.goesOn = some g → g.act = f.act → R.EdgeTaken src m prior s f g m1 st1
  enters : R.Described src env start (m :: prior) → ∀ s f st callers o header seen next, m.strand? s = some st →
    st.pending = [] → st.mode = .atomic o header seen next → st.frames = f :: callers →
    ∀ m1 st1 g, stepBy (R.code src) env m s = some m1 → m1.strand? s = some st1 → st1.goesOn = some g →
      R.EdgeTaken src m prior s f g m1 st1
  ends : R.Described src env start (m :: prior) → ∀ s f st, Ready m s f → m.strand? s = some st →
    ¬ PassesCall (R.symbolic src) (SPt.of f.point) →
    ∀ store events rs,
      execRow st.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events (.ret rs) →
      R.EndsAt src (m :: prior) s f rs
  stops : R.Described src env start (m :: prior) → ∀ s why, stepStrand (R.code src) env m s = .stop (.stuck why) →
    stuckOwner why = some .operations → R.SiteReached src

/-- `FormsTake.arrives` alone: an arrival after a point that makes no call is
reached from a run there. -/
def ArrivalsReached (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f → ∀ p, R.lastPoint src prior s f = some p →
    ¬ PassesCall (R.symbolic src) (SPt.of p) → R.ReachedFrom src m prior s f (SPt.of p)

/-- Each form of a statement's row is its walks and writes in an order its
edge's acts allow, among them the forms whose row consumes first; and each
return and failed propagation is at its end. -/
def FormsReachEdges : Prop :=
  StepStaysCovered → AcceptedCodeFormed → ReferencesSelect → WritesTakeActs → ExpressionsTakeActs →
    OthersAndAtomic → EveryDescribed StepsTakeEdges

/-- From the step that executed a row to the strand's next arrival, the
releases it owes, its wait and the steps of other sources leave what its edge's
acts left, wherever the state at the next point reads; and the way to that point
passes the joins, headers and invariant statements between. -/
def EdgesReachArrivals : Prop :=
  StepStaysCovered → AcceptedCodeFormed → ReferencesSelect → WritesTakeActs → ExpressionsTakeActs →
    OthersAndAtomic → FormsReachEdges → EveryDescribed ArrivalsReached

/-- Each form of a statement's row takes the acts of its edge, to its next
arrival or its end. `FormsReachEdges` and `EdgesReachArrivals` give it. -/
def FormsTakeActs : Prop :=
  StepStaysCovered → AcceptedCodeFormed → ReferencesSelect → WritesTakeActs → ExpressionsTakeActs →
    OthersAndAtomic → EveryDescribed FormsTake

/-! ## The reads of the clauses (#2001) -/

/-- What the clauses read is there, each reference among it having the one
target it selects. -/
def SelectedReadsAvailable : Prop := ReferencesSelect → ClauseReadsAvailable

end Kernel
