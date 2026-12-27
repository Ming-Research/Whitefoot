import Whitefoot.RowActsStatements.Evaluation

/-!
See `research/investigations/spec-redesign/LEAN-L8/RowForms.md` for the division at the step that takes an edge.
-/

namespace Kernel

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
          (hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src) (Code.rowAt (R.code src) g.point g.act) g.point
            g.readAct) = true

/-- What one step of a strand is of the edges of its point, but for a call. It
is of the steps of the source's rows (`InSource`): a definition the build
supplies has no edges.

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
  goes : R.Described src env start (m :: prior) → ∀ s f, Ready m s f → R.InSource src f.point →
    ¬ PassesCall (R.symbolic src) (SPt.of f.point) → ∀ m1 st1 g, stepBy (R.code src) env m s = some m1 → NoneTaken m1 →
      m1.strand? s = some st1 →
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
  ends : R.Described src env start (m :: prior) → ∀ s f st, Ready m s f → R.InSource src f.point → m.strand? s = some st →
    f.point.returnsMember = false → ¬ PassesCall (R.symbolic src) (SPt.of f.point) →
    ∀ store events rs,
      execRow st.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events (.ret rs) →
      R.EndsAt src m prior s f rs (m.afterRow s store events)
  stops : R.Described src env start (m :: prior) → ∀ s why, RunsSource (R := R) src m s →
    stepStrand (R.code src) env m s = .stop (.stuck why) → stuckOwner why = some .operations → R.SiteReached src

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
    ReferentsTyped → ReferentsKnown → ReferentsLedAlike → EveryDescribed WritesTake → ExpressionsTakeActs → OthersAndAtomic →
      EveryDescribed StepsTakeEdges

end Kernel
