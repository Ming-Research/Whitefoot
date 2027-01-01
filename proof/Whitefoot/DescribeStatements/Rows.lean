module

public import Whitefoot.DescribeStatements.Others
public import Whitefoot.SourceRootTypes

/-!
An executed row is a symbolic run over its edge's acts, possibly
up to an undefined operation. A member run in order executes the source
statement's row (`SiteCode.member_row`). The row that begins a site evaluates
no arguments. See `research/investigations/spec-redesign/LEAN-L8/RowEvaluation.md`
and `RowForms.md` for the division of this piece.
-/

@[expose] public section


namespace Kernel

variable {R : Reader}

/-! ## Piece 2: a row and the acts of its edge -/

/-- Whether a row that ends so evaluated the arguments of the call at its
point. The join of a started call evaluates none: the start did. A site may read
outer references and then launch its members in a separate row. Both rows
leave the evaluation of arguments to the members (`SiteCode.member_row`). -/
def Control.evaluatesArguments : Control SourcePt → Bool
  | .joinOne _ _ | .overlap _ _ _ => false
  | .goto next =>
    match next.caller with
    | some (.launch ..) => false
    | _ => true
  | _ => true

/-- A start or a self-tail transfer finishes in the argument store. A host or body call can take
its destination [OP-12], preserving the shape above it and the active
activations. A declared operation can be followed by further
evaluation in this row, including consumptions [EXEC-3]. -/
def ArgumentStoresAgree (t store : Store) (events : List RowEvent) (c : Control SourcePt) : Prop :=
  match c with
  | .start .. | .tail .. => t = store
  | .host _ _ _ dest _ _ => BodyStoresAgree t store [dest]
  | .call _ _ dests _ =>
      BodyStoresAgree t store dests
  | _ => ∀ q : Place, (∀ x ∈ RowEvent.accesses events, x.writes = true → x.place.overlaps q = false) →
      t.get? q = store.get? q

/-- The read comparison used by a host argument and its postconditions. -/
theorem BodyStoresAgree.single_read {a b : Store} {dest : Place} (same : BodyStoresAgree a b [dest])
    (p : Place) (away : b.get? dest = none → dest.overlaps p = false) : a.get? p = b.get? p := by
  apply same.1
  intro d hd empty
  obtain rfl := List.mem_singleton.mp hd
  exact away empty

/-- What the evaluation of a call's arguments gives, of a row at a point that
makes a call: from the row's arrival `a` the acts before the call are taken to
`a1`, and the values the call is given are the row's. Those acts make no
binding of the activation and no store its entry, so every root keeps its
place, and they pass no join, so the arrival keeps what the joins took.

`store`, `events` and `c` are what the row of the frame `f` ended with in the
machine `m`. A start or transfer keeps the whole store after the acts. An operation
run in place keeps it off the row's writes, which include consumptions
while evaluating the assignment target. A call into a body or to the host agrees with it
away from destinations left empty: an in-place update takes its target's value, which the acts read, and
leaves it to the return or the host to put one there [OP-12]. So they agree at the target
of `x = f(&x)`. Where the row enters a body or starts a call, its activation's
arguments are the values. A host call passes the owned arguments. A returning
host call also names the places selected by the references its row writes, in
row order. A host's arguments also keep their references: no binding of the
caller that the row left empty holds a place, a range's base or a key set of
one, since a move among the arguments that ended one is refused at the call
[PRE-1, EFF-5]. Where the row carries the call out in place, the operation it ran
had the arguments as operands. The operation ran once, so its operands and its
result are the same whatever valuation reads them, and `a1` is where that
evaluation left the row (`CalledInPlace`): in its store, with exactly the
references valid that are after its records. It is said of no row that
evaluates none (`Control.evaluatesArguments`). -/
def ArgumentsGiven (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (s : StrandId) (f : Frame SourcePt)
    (st : State (R.setting src)) (before : List (Act (R.setting src))) (info : CallInfo (R.setting src))
    (a : ArrivalAt (R.setting src)) (inputs : SValuation → Prop) (store : Store) (events : List RowEvent)
    (c : Control SourcePt) (a1 : ArrivalAt (R.setting src)) (values : SValuation → Prop) : Prop :=
  ActsTaken (R.setting src) st before a a1 inputs values ∧ a1.entry = a.entry ∧ a1.place = a.place ∧
    a1.took = a.took ∧
    ArgumentStoresAgree a1.store store events c ∧
    match c with
    | .call _ args _ _ | .start _ args _ _ _ | .tail _ args _ =>
      ∀ v, values v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
        ∃ params, ReturnArgs (R.setting src) (st.applyAll before) info v params ∧ ∀ e ∈ params, (e.name, e.held) ∈ args
    | .host fn args _ _ writes _ =>
      ∀ v, values v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
        ∃ params, ReturnArgs (R.setting src) (st.applyAll before) info v params ∧
          fn = info.callee ∧ HostValuesAgree params args ∧
          writes = ((R.setting src).rowWrites info.callee).flatMap (fun w => selectedBy params w.1) ∧
          ∀ e ∈ params, ∀ y, store.root? (.binding f.act y) = none →
            e.held.endedBy (.consume (Place.binding f.act y)) = false
    | .endExecution fn args _ _ =>
      ∀ v, values v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
        ∃ params, ReturnArgs (R.setting src) (st.applyAll before) info v params ∧
          fn = info.callee ∧ HostValuesAgree params args
    | _ => ∃ own r targs ws, CalledInPlace R src m s f info.callee targs a1.store own r ∧
        ValidAs m s f.readAct own (st.applyAll before) a1 ∧
        (R.params src).operation info.callee targs ws = .ok r ∧
        ∀ v, values v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
          ∃ params, ReturnArgs (R.setting src) (st.applyAll before) info v params ∧
            params.map (·.held) = ws.map Held.owned

/-- The acts that evaluate a call's arguments are taken, to some arrival and
with some values (`ArgumentsGiven`). -/
def ArgumentsTaken (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (s : StrandId) (f : Frame SourcePt)
    (st : State (R.setting src)) (before : List (Act (R.setting src))) (info : CallInfo (R.setting src))
    (a : ArrivalAt (R.setting src)) (inputs : SValuation → Prop) (store : Store) (events : List RowEvent)
    (c : Control SourcePt) : Prop :=
  ∃ a1 values, ArgumentsGiven R src m s f st before info a inputs store events c a1 values

/-- What a row that evaluates a call's arguments takes of them: the acts that do
(`ArgumentsTaken`). It opens no atomic statement's state.

- `calls`: a row at a point that makes a call, where it evaluates the arguments
  (`Control.evaluatesArguments`). What the call then gives is
  `EntriesAndReturns`'.
- `starts`: a row that starts a call, whether or not a binding takes the result
  [WAIT-3]. The start owes the callee's requirements (`SrcCode.owedCalls`), so
  what the started function finds at its entry is read here; its join, where it
  has one, is a point that makes the call. -/
structure CallsTake (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop where
  calls : R.Described src env start (m :: prior) → ∀ s f strand, Ready m s f → m.strand? s = some strand →
    ∀ q before info after st inputs,
      SymCode.into (R.symbolic src) q = .continuation (SPt.of f.point) before info after →
      R.stateAt src (SPt.of f.point) = some st →
      R.Walked src s f.readAct (m :: prior) (SPt.of f.point) (R.reading src m prior s f) inputs →
    ∀ store events c,
      execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events c →
      c.evaluatesArguments = true →
      (R.symbolic src).opens (PointReading.statement f.point) = [] ∧
        ArgumentsTaken R src m s f st before info (R.reading src m prior s f) inputs store events c
  starts : R.Described src env start (m :: prior) → ∀ s f strand, Ready m s f → m.strand? s = some strand →
    ∀ before info st inputs,
      (SPt.of f.point, before, info) ∈ (R.symbolic src).starts →
      R.stateAt src (SPt.of f.point) = some st →
      R.Walked src s f.readAct (m :: prior) (SPt.of f.point) (R.reading src m prior s f) inputs →
    ∀ store events entry args dest next rel,
      execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] =
        .ok store events (.start entry args dest next rel) →
      (R.symbolic src).opens (PointReading.statement f.point) = [] ∧
        ArgumentsTaken R src m s f st before info (R.reading src m prior s f) inputs store events
          (.start entry args dest next rel)

/-- What each form of a statement's row is of its edge, but for a call. It is of
the rows of the source alone: a definition the build supplies has no edges
(`InSource`).

- `arrives`: where the activation arrived before at a point that makes no
  call, its arrival is reached from a run there: the row's edge is the way,
  its acts taken as the row took them, among them that each write is apart
  from what another root reads (`PlaceApart`), and the versions of the
  reference parameters' referents follow the store there. The step of an
  overlap member's return makes no edge of a row (`SiteStepsTake.returns`).
- `ends`: a row that returns, at a point that makes no call, is at an end that
  names what it returns. A member's return ends no activation of the source.
- `stops`: a strand that is stuck for a reason of an operation's reached a site
  that is undefined, at a row or in the guard of an atomic statement. -/
structure FormsTake (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop where
  arrives : ∀ s f, Ready m s f → R.InSource src f.point → Reader.Arrives (m :: prior) s f →
    ∀ p, R.lastPoint src prior s f = some p → p.returnsMember = false → ¬ PassesCall (R.symbolic src) (SPt.of p) →
      R.ReachedFrom src m prior s f (SPt.of p)
  ends : R.Described src env start (m :: prior) → ∀ s f st, Ready m s f → R.InSource src f.point →
    m.strand? s = some st →
    f.point.returnsMember = false → ¬ PassesCall (R.symbolic src) (SPt.of f.point) →
    ∀ store events rs,
      execRow st.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events (.ret rs) →
      R.EndsAt src m prior s f rs (m.afterRow s store events)
  stops : R.Described src env start (m :: prior) → ∀ s why, RunsSource (R := R) src m s →
    stepStrand (R.code src) env m s = .stop (.stuck why) → stuckOwner why = some .operations → R.SiteReached src

/-- What a row executed is of its edge: what its form is, and that the arguments
of a call it makes or starts are taken. -/
structure RowsTake (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop extends FormsTake R src env start m prior where
  calls : CallsTake R src env start m prior

/-- A row takes the acts of its edge, where other sources keep what a state
reads and give an atomic statement's state a place of its own. The state at
each point covers the arrivals there, so what acceptance derived in it holds. -/
def RowTakesActs : Prop :=
  StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → OthersAndAtomic → EveryDescribed RowsTake

end Kernel
