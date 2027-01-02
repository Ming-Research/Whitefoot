module

public import Whitefoot.RowActsStatements.Evaluation

/-!
See `research/investigations/spec-redesign/LEAN-L8/RowForms.md` for the division at the step that takes an edge.
-/

@[expose] public section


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

/-- A root of the store that the state `st` is read under at the arrival `a`: a
named constant, or the one a root of the state is placed below. -/
def ReadUnder {σ : StateSetting} (st : State σ) (a : ArrivalAt σ) (x : Root) : Prop :=
  (∃ k, x = .constant k) ∨ ∃ r ∈ st.roots, ∃ p, a.place r.1 = some p ∧ p.root = x

/-- By the acts `gone`, roots leave scope one by one from the state `st`, and
the arrival goes from `a` to `b`, only its history changing: each leaving keeps
the validity `historyLeft` says it does, and each arrival passed, `a` and `b`
among them, counts references as valid as the trace `t` does with the ends of
`ends` so far (`validAt`), since the way may pass an invariant statement between
two of them. No valuation is asked of these acts, as none reads a value. -/
inductive LeavesIn {σ : StateSetting} (act : ActId) (t : Array Event) (ends : List Root) :
    State σ → List (Act σ) → ArrivalAt σ → ArrivalAt σ → Prop
  | nil (st : State σ) (a : ArrivalAt σ) : Reader.validAt st act t ends a = true → LeavesIn act t ends st [] a a
  | cons (st : State σ) (root : String) (gone : List (Act σ)) (a : ArrivalAt σ) (h : σ.History) (b : ArrivalAt σ) :
      Reader.validAt st act t ends a = true → historyLeft st a { a with history := h } root = true →
      LeavesIn act t ends (st.perform (.leave root)) gone { a with history := h } b →
      LeavesIn act t ends st (.leave root :: gone) a b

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
them, `made`, lead to the arrival `a`, which has the validity of the moment `t`
and, at each ordinary root the state there has, what the moment's store holds
(`Reader.holdsAt`). The bindings that leave change no store, so one comparison
serves every arrival from there on.

`gone` is every such act at the edge's end, and each arrival they pass has the
validity with the ends of `ends` so far (`LeavesIn`). They are so taken in any
order. The way may pass an invariant statement between any two of them, where
the roots that are no more in that statement's scope have left: the bindings of
the blocks that end before it, and also a value the statement held for a moved
part, whose leaving is the edge's last act. An earlier leaving is among `made`,
and is of no root in scope before any statement: a failed propagation ends the
root that holds its outcome before it constructs what it returns and consumes
the owners the return releases. The leaving of a root placed at an object's
state is among `made` too: it is the completion of an atomic statement, which
is in the trace `t` and ends the references into the state [SHARE-2], so the
arrival before it need not agree with `t`. An atomic statement's binding and the
object's state it names are two roots. The state's (`referentName`) is in no
statement's `rootsBefore` and leaves on the edge of the statement's completion,
from phase 7 to 8 or from 12 to 13. The binding is in `rootsBefore` of each
statement of the block, stands at a place of its own and leaves in `gone`, on
the edge from phase 8 or, where the block returns, with the activation's others.

A binding of `ends` that the state after all the acts still has, as after the
row of a return, is one the state at the next point has too. That state can have
fewer roots, since a join keeps those its inputs share, and a binding it had lost
would count as ended there and at no arrival before.

`a` has each root where that reading has it, but for the state of an atomic
statement the edge enters, where each opened root names the held object its binding points to.
The store of `a` and that of `m1`, once the releases the strand owes are done,
hold the same at each root the state after all the acts is read under
(`ReadUnder`), and the versions follow the second. That is of whole roots, and
not of the places one valuation selects (`Untouched`): the run at the row can
admit a valuation that covers the later arrival and is not known to cover `a`,
as before the function's first act, and it is then covered by the same reads.
Elsewhere they differ: the row fills or empties a hidden slot, or makes an
object or a context, and no act does. What the hidden slots of the next point
hold in `m1` is therefore said apart. The run at the row has the arguments of
the calls the activation started before (`StartedHold`), and a row that starts
one gives those of its own (`StartGives`). `inputs` are the valuations the run
at the row admits, and `out` those that `made` leaves, which the bindings that
leave change nothing of. -/
def Reader.EdgeTakenBy (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt))
    (s : StrandId) (f g : Frame SourcePt) (m1 : Machine SourcePt) (st1 : Strand SourcePt) (t : MomentView)
    (ends : List Root) (inputs : SValuation → Prop) : Prop :=
  ∃ fn e st0 made gone a out, (R.source src).fn? f.point.fn = some fn ∧
    e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point ∧
    e.dst = g.point ∧ e.call = none ∧ e.exit = none ∧
    R.stateAt src (SPt.of f.point) = some st0 ∧
    R.StandingWalk src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs ∧
    R.StartedHold src (m :: prior) s f inputs ∧ R.StartGives src m s f (st0.applyAll e.acts) out ∧
    e.acts = made ++ gone ∧
    ActsTaken (R.setting src) st0 made (R.reading src m prior s f) a inputs out ∧
    (∀ root, .leave root ∈ made → ∀ pos, root ∉ rootsBefore fn pos) ∧
    (∀ root, .leave root ∈ gone → ∀ o, a.place root ≠ some { root := .state o, path := [] }) ∧
    Reader.holdsAt (st0.applyAll made) t.store a = true ∧
    (∀ gone' : List (Act (R.setting src)), gone'.Perm gone →
      ∃ b, LeavesIn g.readAct t.trace ends (st0.applyAll made) gone' a b) ∧
    (∀ next, R.stateAt src (SPt.of g.point) = some next → ∀ r ∈ (st0.applyAll e.acts).roots,
      Root.binding g.readAct r.1 ∈ ends → (next.rootVer r.1).isSome = true) ∧
    (∀ r, e.opens.any (·.1 == r) = false → a.place r = (R.reading src m prior s f).place r) ∧
    (∀ r ∈ e.opens, ∃ o ∈ st1.holding, a.place r.1 = some { root := .state o, path := [] } ∧
      referredPlace m1.store g.readAct r.2 = a.place r.1) ∧
    StrandLocal.SameOn (ReadUnder (st0.applyAll e.acts) a) a.store (m1.store.emptied st1.owedPlaces) ∧
    ∀ v, out v → CoversUnder (R.setting src) (st0.applyAll made) a v →
      let a1 := { a with store := m1.store.emptied st1.owedPlaces }
      versionsFollow (R.setting src) (st0.applyAll e.acts) v a1 = true ∧
        slotsAgree (R.setting src) (st0.applyAll e.acts) v a1 g.readAct
          (hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src) (Code.rowAt (R.code src) g.point g.act) g.point
            g.readAct) = true

/-- `EdgeTakenBy` of some run at the row. -/
def Reader.EdgeTaken (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt))
    (s : StrandId) (f g : Frame SourcePt) (m1 : Machine SourcePt) (st1 : Strand SourcePt) (t : MomentView)
    (ends : List Root) : Prop :=
  ∃ inputs, R.EdgeTakenBy src m prior s f g m1 st1 t ends inputs

/-- The run that admits `inputs` is one at the machine that executed the row of
frame `f`, from which the strand `s` has waited since: the last machine of
`prior` at which the strand executes a row, whose reading the run stands at.
`Reader.Described` gives the run there, and `OthersKeep.waits` that it stands at
the later readings of the wait (`Reader.Standing`). -/
def Reader.RunAtRow (R : Reader) (src : SourceProgram) (prior : List (Machine SourcePt)) (s : StrandId)
    (f : Frame SourcePt) (inputs : SValuation → Prop) : Prop :=
  ∃ made earlier, (made :: earlier) <:+ prior ∧ Ready made s f ∧
    (∀ n later, (n :: later) <:+ prior → earlier.length < later.length → ∀ g, ¬ Ready n s g) ∧
    R.Traced src s f.readAct (made :: earlier) (SPt.of f.point) (R.reading src made earlier s f) inputs

/-- What one step of a strand is of the edges of its point, but for a call. It
is of the steps of the source's rows (`InSource`): a definition the build
supplies has no edges.

- `goes`: a row at a point that makes no call, after which the strand goes on
  in the same activation, took an edge to the point it goes on at. The
  execution must still be live. The final return of the entry function
  keeps its frame but has only an exit, covered by `ends`. Of a row
  that ends scopes or leaves releases, the arrivals agree with
  `Reader.leftView`, and of any other with the machine after the step.
- `enters`: a strand that waits at the guard of an atomic statement and whose
  step lets it into the block took the edge into it, from the reading of the
  machine that tested the guard. The run it stands at is the one at the machine
  that executed the statement's row (`Reader.RunAtRow`), and the way to the next
  arrival begins at the reading of the first machine (`Reader.Begins`).
- `ends`, `stops`: as in `FormsTake`; each speaks of one step already. -/
structure StepsTakeEdges (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop where
  goes : R.Described src env start (m :: prior) → ∀ s f, Ready m s f → R.InSource src f.point →
    ¬ PassesCall (R.symbolic src) (SPt.of f.point) → ∀ m1 st1 g, stepBy (R.code src) env m s = some m1 → m1.ended = none → NoneTaken m1 →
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
      ∃ inputs, R.RunAtRow src prior s f inputs ∧ R.EdgeTakenBy src m prior s f g m1 st1 m1.view [] inputs
  ends : R.Described src env start (m :: prior) → ∀ s f st, Ready m s f → R.InSource src f.point → m.strand? s = some st →
    f.point.returnsMember = false → ¬ PassesCall (R.symbolic src) (SPt.of f.point) →
    ∀ store events rs,
      execRow st.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events (.ret rs) →
      R.EndsAt src m prior s f rs (m.afterRow s store events)
  stops : R.Described src env start (m :: prior) → ∀ s why, RunsSource (R := R) src m s →
    stepStrand (R.code src) env m s = .stop (.stuck why) → stuckOwner why = some .operations → R.SiteReached src

/-! ### The forms in four groups

`FormsReachEdges` speaks of every form of a statement at every phase. The
forms fall into four groups by what their proofs need, and each group has a
statement of its own. -/

/-- The groups of the points of a source's code, by the row there. -/
inductive RowGroup where
  /-- A jump, or one expression and what is made of its value where it stands:
  a binding, a write, a test. -/
  | plain
  /-- Values are taken out of what holds them: a `match`, a destructuring, a
  counted loop, the row that goes on once a call returned or an object was
  made, both rows of a statement that moves a part, a stage of a returned
  list. -/
  | taking
  /-- Objects and contexts: an atomic statement, the creation or share of an
  object, a start, a join. -/
  | sharing
  /-- A return or a propagation, whichever way it goes. -/
  | returning
  deriving DecidableEq, Repr

/-- The group of a statement's phase 0. A call takes its arguments, which is
all that is left to say of its row where the strand enters no function. -/
def openingGroup {σ : StateSetting} (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (caller : String) (s : Tree) : RowGroup :=
  let es := rowExprs s
  if es.any fun e => (objectOf prm src e).isSome || (startedCall? prm src caller e).isSome then .sharing
  else if s.prod == "return_stmt" || (propagated? s).isSome then .returning
  else if es.any fun e => callsFunction prm src caller e || (declaredCall? prm sp src caller e).isSome then .taking
  else match s.prod with
  | "atomic_stmt" => .sharing
  | "loop_stmt" | "invariant_stmt" | "break_stmt" | "continue_stmt" | "expr_stmt" | "give_stmt" | "if_stmt"
  | "set_stmt" => .plain
  | "let_stmt" =>
    if (formOf s).isSome then .taking
    else match valueForm? s with
      | some v => if v.prod == "value_if" then .plain else .taking
      | none => .plain
  | _ => .taking

/-- The group of a phase of a statement whose row is `stmtRow`'s. -/
def stmtGroup {σ : StateSetting} (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (caller : String) (s : Tree) (phase : Nat) :
    RowGroup :=
  if leavePhase 0 ≤ phase then .plain
  else match phase with
  | 0 => openingGroup prm sp src caller s
  | 8 => .plain
  | 5 | 6 | 7 | 12 | 15 => .sharing
  | 13 => if s.prod == "return_stmt" || s.prod == "let_stmt" then .returning else .sharing
  | 4 | 9 | 14 | 17 => .returning
  | 1 =>
    if s.prod == "loop_stmt" then .plain
    else if s.prod == "return_stmt" || (propagated? s).isSome then .returning
    else .taking
  | _ => .taking

/-- The group of a point, by the row `sourceRowWith` gives there. A returned
list begins at phase 0 with its first expression; its later stages have the
numbers of the phases by which a test leaves a block (`leavePhase`). -/
def pointGroup {σ : StateSetting} (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (pt : SourcePt) :
    RowGroup :=
  match (src.fn? pt.fn).bind (posInfo · pt.pos) with
  | none => .plain
  | some pi =>
    match listStage? prm src pt.fn pi.stmt pt.phase with
    | some (es, _, _) =>
      if pt.phase = 0 then
        match es.head? with
        | some e =>
          if (partMove? pi.scope (.node "return_stmt" [e])).isSome then .taking
          else if (objectOf prm src e).isSome then .sharing
          else .returning
        | none => .returning
      else .taking
    | none =>
      match statementMove? prm src pt.fn pi.scope pi.stmt with
      | none => stmtGroup prm sp src pt.fn pi.stmt pt.phase
      | some m =>
        if pt.phase = 0 then .taking
        else if pt.phase = afterPartMove then
          match openingGroup prm sp src pt.fn m.stmt with
          | .plain => .taking
          | group => group
        else stmtGroup prm sp src pt.fn m.stmt pt.phase

/-- `pointGroup` under the reader's parameters. -/
def Reader.rowGroup (R : Reader) (src : SourceProgram) (pt : SourcePt) : RowGroup :=
  pointGroup (R.params src) (R.stateParams src) (R.source src) pt

/-- `StepsTakeEdges` of the points of one group. A row that is stuck for an
operation's domain or a subscript reached a site (`stops`), and so did the
test of a guard (`guards`), which is of the group of atomic statements as the
step into their block is (`enters`). Host termination can leave a waiting frame in place.
A guard is tested only while execution is live and no other strand holds an object
the statement names. -/
structure GroupTakesEdges (group : RowGroup) (R : Reader) (src : SourceProgram) (env : Env)
    (start : EntryStart) (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop where
  goes : R.Described src env start (m :: prior) → ∀ s f, Ready m s f → R.InSource src f.point → R.rowGroup src f.point = group →
    ¬ PassesCall (R.symbolic src) (SPt.of f.point) →
    ∀ m1 st1 g, stepBy (R.code src) env m s = some m1 → m1.ended = none → NoneTaken m1 →
      m1.strand? s = some st1 → st1.goesOn = some g → g.act = f.act →
      ∀ strand store events c, m.strand? s = some strand →
        execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events c →
        match c with
        | .scopeExit names rel _ =>
          let gone := names.map (Root.binding f.act)
          R.EdgeTaken src m prior s f g m1 st1 (R.leftView src m s g strand.reach store events gone rel) gone
        | _ => R.EdgeTaken src m prior s f g m1 st1 m1.view []
  ends : R.Described src env start (m :: prior) → ∀ s f st, Ready m s f → R.InSource src f.point → R.rowGroup src f.point = group →
    m.strand? s = some st → f.point.returnsMember = false → ¬ PassesCall (R.symbolic src) (SPt.of f.point) →
    ∀ store events rs,
      execRow st.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events (.ret rs) →
      R.EndsAt src m prior s f rs (m.afterRow s store events)
  stops : R.Described src env start (m :: prior) → ∀ s f st why, Ready m s f → R.InSource src f.point → R.rowGroup src f.point = group →
    m.strand? s = some st → execRow st.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .stuck why →
    stuckOwner why = some .operations → R.SiteReached src
  enters : group = .sharing → R.Described src env start (m :: prior) → ∀ s f st callers o header seen next,
    m.strand? s = some st → st.pending = [] → st.mode = .atomic o header seen next → st.frames = f :: callers →
    ∀ m1 st1 g, stepBy (R.code src) env m s = some m1 → m1.strand? s = some st1 → st1.goesOn = some g →
      ∃ inputs, R.RunAtRow src prior s f inputs ∧ R.EdgeTakenBy src m prior s f g m1 st1 m1.view [] inputs
  guards : group = .sharing → m.ended = none → R.Described src env start (m :: prior) → ∀ s st o header seen next why,
    m.strand? s = some st → st.completed = false → st.pending = [] → st.mode = .atomic o header seen next →
    (∀ y ∈ m.strands, y.id ≠ s → ∀ i ∈ header.held o, i ∉ y.holding) →
    evalTest (header.held o) (header.test (seen.map (·.1))) m.store [] = .error why → stuckOwner why = some .operations →
    R.SiteReached src

/-- What every group is proved from: the parts of `RowTakesActs` before the
forms. -/
def GroupReachesEdges (group : RowGroup) : Prop :=
  RunsCovered → AcceptedCodeFormed → SourceRootsTyped → EveryDescribed KeepsWays → ReferencesSelect →
    ReferentsTyped → ReferentsKnown → ReferentsLedAlike → EveryDescribed KeepsRootKeys → EveryDescribed WritesTake →
      ExpressionsTakeActs → OthersAndAtomic →
      EveryDescribed (GroupTakesEdges group)

/-- The jumps, and the statements of one expression that enters no function
and makes no object (#2025). -/
def PlainFormsReachEdges : Prop := GroupReachesEdges .plain

/-- The forms that take values out of what holds them (#2122). -/
def TakingFormsReachEdges : Prop := GroupReachesEdges .taking

/-- The forms of objects and contexts (#2123). The edge into an atomic block adds
what the type of the object's state says of it, which `GuardedStatesTyped` gives. -/
def SharingFormsReachEdges : Prop := GuardedStatesTyped → GroupReachesEdges .sharing

/-- The returns and the propagations, a success of one among them (#2124). -/
def ReturningFormsReachEdges : Prop := GroupReachesEdges .returning

/-- Each form of a statement's row is its walks and writes in the order of its
edge's acts; and each return and failed propagation is at its end. Its proof gives the parts before
it which records the row made by an act (`InRow`), that it came to the walk or
the write (`RowPrefix`, `RowWrites`) or left the release (`RowReleases`), that
the arrival has the complete values the row can read at a walk
(`KeepsComplete`), and that the versions follow the store after an act that
does not change it (`FollowsAfter`). The four groups of forms give it
(`formsReachEdges_of_groups`). -/
def FormsReachEdges : Prop :=
  RunsCovered → AcceptedCodeFormed → SourceRootsTyped → EveryDescribed KeepsWays → ReferencesSelect →
    ReferentsTyped → ReferentsKnown → ReferentsLedAlike → EveryDescribed KeepsRootKeys → EveryDescribed WritesTake →
      ExpressionsTakeActs → OthersAndAtomic → GuardedStatesTyped →
      EveryDescribed StepsTakeEdges

end Kernel
