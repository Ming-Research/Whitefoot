module

public import Whitefoot.DescribeProof.CallPath
public import Whitefoot.DescribeProof.EntryCalls
public import Whitefoot.DescribeProof.EntryRows
public import Whitefoot.DescribeProof.Returns.Arrival
public import Whitefoot.DescribeProof.Returns.Physical
public import Whitefoot.DescribeProof.Returns.Shown
public import Whitefoot.DescribeProof.WaysKept.Slots
public import Whitefoot.EntryReturnStatements
public import Whitefoot.OwnProofs.CallWrites

/-!
# What the store after a call takes (#2179)

`ReturnsKeepStore` and the statements it takes that no work has proved.
Each speaks of one call that ran a body and returned (`BodyReturn`). The last
two speak also of a self-tail transfer whose activation, or one that replaced
it, returned (`TransferReturn`): the same is asked of the writes and lengths
in the replaced activation's own versions.

- `ArgumentPlacesNamed` (#2257): the saved locations of each reference the call
  passes name what it holds in the caller's version.
- `WrittenPartsResolve`: each entry the call writes selects places in the
  store and in the version, and the two lists are the same.
- `LengthsFollowed`: a slot that a reference passed goes through is lost
  only by an event that ends the reference, and a reference to the length
  of a selection of a map's entries still selects it.

The last two are #2258's to prove. Of a call of a definition the build
supplies, `suppliedCallsKept` (`SuppliedSteps.lean`) proves `SuppliedCallsKept`
and `suppliedTableTransfer` (`TableTransfer.lean`) proves
`SuppliedTableTransfer`. `ObservationResult.lean` proves
`ShownPartsAlike` for the parts visible to the caller after the call
that its writes through the same parameter do not cover.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open StateProof
open StateProof.CallWrites (chosenTargets pathOf)

/-- A supplied entry is identified by the target at the actual call site.
Keep the declaration and its layout together for the comparison at entry. -/
def SuppliedAt (R : Reader) (src : SourceProgram) (caller entry : SourcePt)
    (passed : List (String × Held)) : Prop :=
  ∃ offset t sig ty written d, (R.params src).target caller.fn offset = some t ∧
    t.kind = .supplied entry ∧ EntryCalls.Gives R src caller false t.name ∧
    R.declaration src t.name = some (sig, ty, written) ∧
    (R.stateParams src).declared t.name = some d ∧ DeclarationAgrees R src t sig ty written d ∧
    R.EntersWith src entry sig ∧ ¬ R.InSource src entry ∧ t.Binds passed ∧
    ∃ path, EntryCalls.AtToken (R.params src) (R.source src) caller offset path

/-- The entry immediately after this call and the path from there
to its return row. An activation number alone does not identify the
arguments in an execution from the initial machine. -/
structure CallInterval (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart)
    (received : start.Formed) (s : StrandId) (made : Machine SourcePt) (earlier : List (Machine SourcePt))
    (strand : Strand SourcePt) (store : Store) (entry : SourcePt) (passed : List (String × Held))
    (n : Machine SourcePt) (later : List (Machine SourcePt)) (k : Frame SourcePt)
    (next : Machine SourcePt) (y : Strand SourcePt) (f : Frame SourcePt) : Prop where
  prefixOfReturn : (next :: made :: earlier) <:+ (n :: later)
  step : stepBy (R.started src start received) env made s = some next
  running : RunningFrame (R.started src start received) env next s y f
  point : f.point = entry
  order : f.act.2 ≤ k.act.2
  bound : EntryRows.Bound next store f.act passed
  fresh : ¬ FrameStep.Allocated made f.act
  path : ReachesAbove (R.started src start received) env s strand.frames.length next n

/-- The exit frame reads the returned values under the contract binder. -/
def bodyResult {σ : StateSetting} (info : CallInfo σ) (act : ActId) (rs : List Owned) :
    RootEntry σ.toRelSetting :=
  ⟨info.contract.result, .binding act info.contract.result, .owned (packResults rs), info.resultTy⟩

/-- At a reference keep the original selection witness. It identifies
the captured argument even if the table operand cannot be evaluated. -/
inductive OrderedOperands (σ : StateSetting) (st : State σ) (v : SValuation) (s : Store) :
    List TableOperand → List (RootEntry σ.toRelSetting) → Prop where
  | nil : OrderedOperands σ st v s [] []
  | value {args params x w} {e : RootEntry σ.toRelSetting}
      (held : e.held = .owned w) (ty : st.tyOf x = some e.ty)
      (read : contentValue (evalAll σ v st) x = some w)
      (rest : OrderedOperands σ st v s args params) :
      OrderedOperands σ st v s (.value x :: args) (e :: params)
  | ref {args params ty} {ts : List TableTarget} {t : TableTarget} {e : RootEntry σ.toRelSetting}
      (only : (ts.filter fun u => u.target.selected v (evalAll σ v st)) = [t])
      (read : contentIn (evalAll σ v st) t.src.ref = some e.held)
      (typed : st.tyOf t.src.ref = some e.ty) (refers : σ.referent e.ty = some ty)
      (target : targetAt σ st v s t.target e.held ty = true)
      (rest : OrderedOperands σ st v s args params) :
      OrderedOperands σ st v s (.ref ts :: args) (e :: params)

/-- Entry may change the binding roots. Both the ordered window places
and the entire list passed to the evaluator remain the same. -/
structure TableStores (σ : StateSetting) (s t : Store)
    (params bound : List (RootEntry σ.toRelSetting)) : Prop where
  places : windowPlaces params = windowPlaces bound
  operands : params.mapM (storeOperand σ s) = bound.mapM (storeOperand σ t)

/-- Facts established before restoration for this valuation. Keep the
selected sources and resolved writes together, since the reference
ordinal alone does not determine a physical path in the old version. -/
structure TableInputs (σ : StateSetting) (st : State σ) (info : CallInfo σ)
    (v : SValuation) (s : Store) (params : List (RootEntry σ.toRelSetting)) : Prop where
  well : st.WellFormed = true
  formed : info.formedIn st = true
  args : ReturnArgs σ st info v params
  initial : ∀ e ∈ params, ∀ r ty, info.refs.lookup e.name = some r → σ.referent e.ty = some ty →
    SelectedSource σ st v s r e.held ty ∧ TargetKept σ st v r
  resolved : ∀ x ∈ callWrites σ info st.canon, ∃ t qs, chosenTargets st v x = [t] ∧
    rowPlaces σ st v s x.1 t x.2 = some qs

/-- Agreement at a successful operand lookup, without equality of entire roots. -/
def WindowValues {σ : StateSetting} (st : State σ) (info : CallInfo σ) (op : String)
    (v : SValuation) (s : Store) : Prop :=
  ∀ t ∈ (tableCall st info op).targets, ∀ p q, t.place v (evalAll σ v st) = some (p, q) →
    (contentValue (evalAll σ v st) t.before).bind (·.at? q) = ownedAt s p

/-- The locations of a source name what its reference holds in the content of
the version `ver` of its root. -/
def SourceWithin {σ : StateSetting} (st : State σ) (v : SValuation) (src : RangeSource) (ver : String) : Prop :=
  src.within σ (v.place src.root) (src.projection.bind (contentIn (evalAll σ v st)))
    (contentIn (evalAll σ v st) src.ref) (st.tyOf src.ref) (st.tyOf ver) (contentValue (evalAll σ v st) ver) = true

/-- `SourceWithin` at the target selected for each reference the call passes. A
reference to the length of a selection of a map's entries holds a word of the
map's table, which no version has. -/
def PassedWithin {σ : StateSetting} (st : State σ) (info : CallInfo σ) (v : SValuation) : Prop :=
  ∀ x r, info.refs.lookup x = some r →
    (∀ word : EntriesWord, contentIn (evalAll σ v st) (st.canon r) ≠ some word.held) →
    ∀ t ver, (st.targetsOf st.nodes.length (st.canon r)).filter (RefTarget.selected v (evalAll σ v st)) = [t] →
      st.rootVer t.root = some ver →
      SourceWithin st v (st.writeSource (st.locationsOf t) t.root (st.canon r)) ver

/-- The version comparison of #2274. The actual entry
and exit stores come from the supplied run. The caller's stores come
from evaluating the arguments and replaying the listed writes. -/
def SuppliedTableTransfer : Prop :=
  ∀ (R : Reader) (w : Witness R) (permits : HostPermits) (src : SourceProgram)
    (env : Env) (start : EntryStart) (received : start.Formed),
    DescribePremises w permits src env start received → RaceFreeRuns (R.started src start received) env →
    ∀ m prior, DescribedSoFar (R := R) src env start received m prior →
    ∀ s act made earlier g strand store events entry passed dests resume,
      CallRow R src prior s act made earlier g strand store events (.call entry passed dests resume) →
    ∀ q before info after st inputs a1 args,
      ArgumentsAt R src made earlier s g q before info after st inputs a1 args →
      ArgumentsGiven R src made s g st before info (R.reading src made earlier s g) inputs store events
        (.call entry passed dests resume) a1 args →
    ∀ k rs atEnd, CalleeEnds R src prior s g.act earlier k rs atEnd →
    ∀ under n later, FrameReturns R src prior s under n later k rs atEnd →
    ∀ next y f, CallInterval R src env start received s made earlier strand store entry passed n later k next y f →
      ArgumentsPassed R src st before info (R.reading src made earlier s g) inputs store entry passed a1 args →
      SelectsReferences R src env start made earlier →
      EntryRows.PassedTo R src made earlier s g strand store events (.call entry passed dests resume)
        entry passed st before info inputs a1 args →
    ∀ op, (R.setting src).rowOp info.callee = some op →
    ∀ sig ty written,
      SuppliedRuns (R := R) src env start next s y f n s under k info.callee sig ty written →
      R.SignatureOf src entry info.callee sig → info.sig.params = sig.params →
      rowExecuted (R.setting src) info.callee (R.enteredWith src sig next s f)
        { name := sig.contract.result, root := .binding k.act sig.contract.result, held := .owned (packResults rs), ty }
        next.store atEnd.store = true →
      TableStores (R.setting src) a1.store next.store (parameters k.act info passed)
        (R.enteredWith src sig next s f) →
    ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
      TableInputs (R.setting src) (st.applyAll before) info v a1.store (parameters k.act info passed) →
      WindowValues (st.applyAll before) info op v a1.store →
      PassedWithin (st.applyAll before) info v →
    ∀ a2, TakenAfter R src (m :: prior) s made earlier g store events (.call entry passed dests resume)
        (callPlaces (R.setting src) (st.applyAll before) info v a1.store) a1 a2 (parameters k.act info passed) atEnd →
      (∀ y, atEnd.strand? s = some y → StrandLocal.SameOn (KeptRoot s y.holding k.act) atEnd.store
        (a2.store.emptied ((Control.call entry passed dests resume).vacated store))) →
      rowExecuted (R.setting src) info.callee (parameters k.act info passed)
        (bodyResult info k.act rs) a1.store a2.store = true →
      rowAgrees (R.setting src) (st.applyAll before) info v a1 a2 (parameters k.act info passed) = true

section

variable {σ : StateSetting}

/-- The physical capture is already known. It remains to compare
the row on that value to the row on the selected part of the version. -/
def WriteParts (st : State σ) (v : SValuation) (s : Store) (x : String × RowRegion)
    (t : RefTarget) (h : Held) (ty : σ.Ty) (actual : Owned) : Prop :=
  let memo := evalAll σ v st
  let parent := (st.projectionOf t.root).bind (contentIn memo)
  let src := st.rangeSource t.root x.1
  let idx := fun y => ((x.2.positions.map fun z => (z, contentIndex memo z)).lookup y).join
  ∃ w stored target ps,
    (st.rootVer t.root).bind (contentValue memo) = some w ∧
    src.stored (v.place t.root) parent s = some stored ∧
    src.selected (v.place t.root) parent h w = some target ∧
    x.2.places σ idx ty h (some actual) = some ps ∧
    x.2.places σ idx ty h (some target) = some ps ∧
    ((st.writeSource (st.locationsOf t) t.root x.1).locs ≠ [] → heldWithin σ st v t x.1 = true) ∧
    ∀ z ∈ ps, ∃ q, pathOf st v t.root x.1 z = some q ∧ StateProof.CallWrites.Takes stored stored q ∧
      ∀ y : Path, y <+: q → y ≠ q → shapeAt (some w) y = shapeAt (some stored) y

/-- For ordinary direct references, check the argument's ancestors
and the physical row separately. Projected and saved captures still
need their version coordinates. -/
def ResolveParts (st : State σ) (v : SValuation) (s : Store) (x : String × RowRegion)
    (t : RefTarget) (h : Held) (ty : σ.Ty) (actual : Owned) : Prop :=
  match h, st.formal? t.root, t.capture with
  | .ref q _, none, .plain =>
    let idx := fun y => ((x.2.positions.map fun z => (z, contentIndex (evalAll σ v st) z)).lookup y).join
    ((st.writeSource (st.locationsOf t) t.root x.1).locs = [] → t.path ≠ [] →
      ∀ p w r, v.place t.root = some p → ownedAt s p = some w → q = ⟨p.root, p.path ++ r⟩ → w.unmapped r = true) ∧
    ((st.writeSource (st.locationsOf t) t.root x.1).locs ≠ [] → heldWithin σ st v t x.1 = true) ∧
    (x.2 ≠ { path := [] } → PhysicalRow σ x.2 idx ty actual)
  | _, _, _ => WriteParts st v s x t h ty actual

end

/-- The original entry copy of a waiting call. Its machine follows
the argument row in this execution. The selection survives through the
returning row, even if the physical holder has been dropped. -/
def OriginalRead (prior : List (Machine SourcePt)) (s : StrandId) (made : Machine SourcePt)
    (earlier : List (Machine SourcePt)) (g : Frame SourcePt) (finish : History)
    (name : String) (v : Held) (i : Nat) : Prop :=
  let a := (g.origin, (made.counts g.origin).acts)
  let r := Root.binding a (entryName name)
  ∃ first f, (first :: made :: earlier) <:+ prior ∧ Ready first s f ∧ f.act = a ∧
    first.store.root? r = some v ∧
    lastBind first.trace r = some (i, heldPlaces v, v.support) ∧
    CallWrites.ContractSelection first.trace finish r (heldPlaces v) v.support

/-- `OriginalRead` for a given first turn `first` of the activation `a`. A
transfer's activation begins later than the step after the transfer, when the
releases it owes have run. -/
def OriginalReadAt (first : Machine SourcePt) (a : ActId) (finish : History) (name : String) (v : Held)
    (i : Nat) : Prop :=
  let r := Root.binding a (entryName name)
  first.store.root? r = some v ∧
    lastBind first.trace r = some (i, heldPlaces v, v.support) ∧
    CallWrites.ContractSelection first.trace finish r (heldPlaces v) v.support

/-- The arguments of a call where they are evaluated, whatever the control of
its row: a call the callee returns to, or a self-tail transfer, after which the
activation runs no more. -/
structure ArgumentsMade (R : Reader) (src : SourceProgram) where
  s : StrandId
  made : Machine SourcePt
  earlier : List (Machine SourcePt)
  g : Frame SourcePt
  q : SPt
  before : List (Act (R.setting src))
  info : CallInfo (R.setting src)
  after : List (Act (R.setting src))
  st : State (R.setting src)
  inputs : SValuation → Prop
  a1 : ArrivalAt (R.setting src)
  args : SValuation → Prop
  ready : Ready made s g
  at_ : ArgumentsAt R src made earlier s g q before info after st inputs a1 args

namespace ArgumentsMade

variable {R : Reader} {src : SourceProgram}

/-- The state at which the arguments are evaluated. -/
def state (b : ArgumentsMade R src) : State (R.setting src) := b.st.applyAll b.before

/-- Each entry the call writes resolves (`ResolveParts`), given the target
its reference selects and that the row passed a typed capture. -/
def Resolves (b : ArgumentsMade R src) (entry : SourcePt) (store : Store) (act : ActId)
    (passed : List (String × Held)) : Prop :=
  ∀ v, b.args v → CoversUnder (R.setting src) b.state b.a1 v →
    ∀ x ∈ callWrites (R.setting src) b.info b.state.canon,
      ∀ w ∈ (R.setting src).rowWrites b.info.callee, b.info.actualWrite b.state.canon w = some x →
      ∀ e ∈ parameters act b.info passed, e.name = w.1 → ∀ t ty, (R.setting src).referent e.ty = some ty →
        chosenTargets b.state v x = [t] →
        targetAt (R.setting src) b.state v b.a1.store t e.held ty = true →
        ∀ sig, R.SignatureOf src entry b.info.callee sig → ∀ p,
        captureTyped (R.setting src) ty (sig.ranges.lookup e.name) b.a1.store p e.held = true →
        ∀ actual, captureContents b.a1.store e.held = some actual → captureContents store e.held = some actual →
        ResolveParts b.state v b.a1.store x t e.held ty actual

/-- For a reference a clause of the return reads through, still valid in the
history `view` those clauses are read in, each slot on its way has the layout
words it had, and a shorter length lost the slot by a consumption
(`WaysKept.LengthChange`). Where the reference is to the length of a selection of
a map's entries, its target also reads the number the map's table holds for that
length, and it is the reference's in the store after the call as well: no
program writes the table [TYPE-2]. `read` gives the record the callee's own
copy of the reference was made by. -/
def Lengths (b : ArgumentsMade R src) (act : ActId) (passed : List (String × Held))
    (view : (R.setting src).History) (read : String → Held → Nat → Prop) (finish : History)
    (a2 : ArrivalAt (R.setting src)) : Prop :=
  ∀ v, b.args v → CoversUnder (R.setting src) b.state b.a1 v →
    ∀ e ∈ parameters act b.info passed, b.info.readsThrough e.name →
      (R.setting src).refValid view e.root = true →
      ∀ ty, (R.setting src).referent e.ty = some ty → (∀ p ∈ heldPlaces e.held, (ownedAt a2.store p).isSome = true) →
      ∀ r, b.info.refs.lookup e.name = some r → b.state.readsTarget r = true →
      ∀ t, (b.state.targetsOf b.state.nodes.length r).filter
        (RefTarget.selected v (evalAll (R.setting src) v b.state)) = [t] →
        targetAt (R.setting src) b.state v b.a1.store t e.held ty = true →
        (t.entriesLength = true → targetAt (R.setting src) b.state v a2.store t e.held ty = true) ∧
        ∀ (p : Place) (a c : Owned) (el tp : (R.setting src).Ty) (path : SPath) (r : Path),
          WaysKept.WalkOrigin b.state v t p el path →
          ownedAt b.a1.store p = some a → ownedAt a2.store p = some c → WaysKept.LiesAlong e.held (p.below r) →
          walkPath (R.setting src) (contentIndex (evalAll (R.setting src) v b.state)) a el path = some (r, tp) →
          ∀ i, read e.name e.held i →
          ∀ (u : Path) (storage : (R.setting src).Ty) (x y : Owned) (z : Int) (n : Nat),
            TypeLeads (R.setting src) (tagsIn a) el u storage → a.at? u = some x → c.at? u = some y →
            ((R.setting src).element storage).isSome = true → (R.setting src).slot storage x z = some n →
            (u ++ (R.setting src).toRelSetting.slotPath storage n) <+: r →
            (∀ path ∈ (R.setting src).layoutSupport storage x (.slot z), x.at? path = y.at? path) ∧
            WaysKept.LengthChange (R.setting src) finish i (.binding act (entryName e.name)) e.held
              (p.below (u ++ (R.setting src).toRelSetting.slotPath storage n)) storage x y z

end ArgumentsMade

/-- A call that ran a body and returned: the row that made it, the arrival
its arguments were evaluated at, and the callee's frame `k` at its end. -/
structure BodyReturn (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt)) where
  s : StrandId
  f : Frame SourcePt
  made : Machine SourcePt
  earlier : List (Machine SourcePt)
  g : Frame SourcePt
  strand : Strand SourcePt
  store : Store
  events : List RowEvent
  entry : SourcePt
  passed : List (String × Held)
  dests : List Place
  resume : SourcePt
  q : SPt
  before : List (Act (R.setting src))
  info : CallInfo (R.setting src)
  after : List (Act (R.setting src))
  st : State (R.setting src)
  inputs : SValuation → Prop
  a1 : ArrivalAt (R.setting src)
  args : SValuation → Prop
  k : Frame SourcePt
  under : Strand SourcePt
  rs : List Owned
  atEnd : Machine SourcePt
  ready : Ready m s f
  arrived : Reader.Arrives (m :: prior) s f
  row : CallRow R src prior s f.readAct made earlier g strand store events (.call entry passed dests resume)
  at_ : ArgumentsAt R src made earlier s g q before info after st inputs a1 args
  given : ArgumentsGiven R src made s g st before info (R.reading src made earlier s g) inputs store events
    (.call entry passed dests resume) a1 args
  ends : CalleeEnds R src prior s g.act earlier k rs atEnd
  running : atEnd.strand? s = some under

namespace BodyReturn

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}

/-- The control of the row that made the call. -/
def control (b : BodyReturn R src m prior) : Control SourcePt := .call b.entry b.passed b.dests b.resume

/-- The callee's parameters, at the bindings that keep what it was passed. -/
def params (b : BodyReturn R src m prior) : List (RootEntry (R.setting src).toRelSetting) :=
  parameters (b.g.origin, (b.made.counts b.g.origin).acts) b.info b.passed

/-- The state at which the arguments are evaluated. -/
def state (b : BodyReturn R src m prior) : State (R.setting src) := b.st.applyAll b.before

/-- The call where its arguments were evaluated. -/
def calling (b : BodyReturn R src m prior) : ArgumentsMade R src where
  s := b.s
  made := b.made
  earlier := b.earlier
  g := b.g
  q := b.q
  before := b.before
  info := b.info
  after := b.after
  st := b.st
  inputs := b.inputs
  a1 := b.a1
  args := b.args
  ready := b.row.ready
  at_ := b.at_

/-- The arrival after the call, its store built from edits at the places `D`. -/
def Restores (b : BodyReturn R src m prior) (D : Place → Prop) (a2 : ArrivalAt (R.setting src)) : Prop :=
  Restored R src (m :: prior) b.s b.made b.earlier b.g b.store b.events b.control b.k.act D b.state b.info
    b.passed b.args b.a1 a2 b.atEnd

/-- What the call of a definition the build supplies owes: its declaration
is the one the symbolic call names, the arguments are apart where its row
writes one, and what it changed lies under the places the call lists. -/
def SuppliedKept (b : BodyReturn R src m prior) : Prop :=
  SuppliedAt R src b.g.point b.entry b.passed →
    ((∃ sig, R.SignatureOf src b.entry b.info.callee sig) ∧
      comparedApart (R.setting src) b.info.sig b.store b.params = true) ∧
    ∃ D : Place → Prop, (∀ d, D d → KeptRoot b.s b.under.holding b.k.act d.root) ∧
      (∀ d, D d → ∀ x, d.root ≠ .constant x) ∧
      CallProof.KeptOutside (KeptRoot b.s b.under.holding b.k.act) D
        (b.a1.store.emptied (b.control.vacated b.store)) b.atEnd.store ∧
      ∀ v, b.args v → CoversUnder (R.setting src) b.state b.a1 v →
        (∀ x ∈ callWrites (R.setting src) b.info b.state.canon,
          ∃ t qs, chosenTargets b.state v x = [t] ∧
            rowPlaces (R.setting src) b.state v b.a1.store x.1 t x.2 = some qs) →
        ListedAt D b.state b.info b.a1 v

/-- The saved locations of what the call passes hold at the caller's version. A
row checks this of a reference it writes through (`heldWithin`). An operand that is
only read has no such check. -/
def ArgumentsWithin (b : BodyReturn R src m prior) : Prop :=
  ∀ v, b.args v → CoversUnder (R.setting src) b.state b.a1 v → PassedWithin b.state b.info v

/-- The entries the call writes resolve (`ArgumentsMade.Resolves`). -/
def Resolves (b : BodyReturn R src m prior) : Prop :=
  b.calling.Resolves b.entry b.store (b.g.origin, (b.made.counts b.g.origin).acts) b.passed

/-- The parts the caller observes only after the call agree with its
versions (`PartialObservations`). -/
def ShownAlike (b : BodyReturn R src m prior) : Prop :=
  ∀ D a2, b.Restores D a2 → ∀ v, b.args v → CoversUnder (R.setting src) b.state b.a1 v →
    PartialObservations b.state v b.a1 a2 (callPlaces (R.setting src) b.state b.info v b.a1.store)

/-- The slots and lengths of the references the return's clauses read through
(`ArgumentsMade.Lengths`). -/
def Lengths (b : BodyReturn R src m prior) : Prop :=
  ∀ D a2, b.Restores D a2 →
    b.calling.Lengths (b.g.origin, (b.made.counts b.g.origin).acts) b.passed
      (ClauseReads.bodyHistory R src (m :: prior) b.made b.earlier b.g b.k b.atEnd)
      (OriginalRead prior b.s b.made b.earlier b.g b.atEnd.trace) b.atEnd.trace a2

end BodyReturn

/-- A self-tail transfer whose call returned [CALL-6]: the row that made it,
the first turn of the activation that replaced the caller's, and the return row
of the activation that ran last at the same depth. Nothing says that the
replaced activation runs again. The strand of the return row can take that
row's step (`stepped`), which need not be the next one of the execution. -/
structure TransferReturn (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart)
    (prior : List (Machine SourcePt)) where
  calling : ArgumentsMade R src
  strand : Strand SourcePt
  callers : List (Frame SourcePt)
  store : Store
  events : List RowEvent
  entry : SourcePt
  passed : List (String × Held)
  rel : List (Place × (Owned → List ObjId))
  next : Machine SourcePt
  first : Machine SourcePt
  since : List (Machine SourcePt)
  begun : Strand SourcePt
  fresh : Frame SourcePt
  under : Strand SourcePt
  n : Machine SourcePt
  later : List (Machine SourcePt)
  k : Frame SourcePt
  rs : List Owned
  atEnd : Machine SourcePt
  row : RanRow (R.code src) calling.made calling.s strand calling.g callers store events (.tail entry passed rel)
  given : ArgumentsGiven R src calling.made calling.s calling.g calling.st calling.before calling.info
    (R.reading src calling.made calling.earlier calling.s calling.g) calling.inputs store events
    (.tail entry passed rel) calling.a1 calling.args
  segment : AboveIn calling.s callers.length next calling.made calling.earlier (n :: later)
  act : fresh.act = (calling.g.act.1, (calling.made.counts calling.g.act.1).acts)
  point : fresh.point = entry
  dests : fresh.dests = calling.g.dests
  installed : ∃ received : start.Formed,
    stepBy (R.started src start received) env calling.made calling.s = some next ∧
    Clearing (R.started src start received) env fresh first since begun
  starts : (next :: calling.made :: calling.earlier) <:+ (first :: since)
  within : (first :: since) <:+ (n :: later)
  ready : Ready first calling.s fresh
  unready : ∀ x l, (x :: l) <:+ since → ∀ y, Ready x calling.s y → y.act ≠ fresh.act
  found : first.strand? calling.s = some begun
  frames : begun.frames = fresh :: callers
  returns : FrameReturns R src prior calling.s under n later k rs atEnd
  level : under.frames = k :: callers
  stepped : ∃ (received : start.Formed) (x : Machine SourcePt),
    stepBy (R.started src start received) env n calling.s = some x

namespace TransferReturn

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {prior : List (Machine SourcePt)}

/-- The history the clauses of the replaced activation's return are read in:
its replacement's own first turn if that transferred again, else the end. -/
def view (b : TransferReturn R src env start prior) : (R.setting src).History :=
  R.history src (ClauseReads.contractHistory b.fresh.act b.k.act b.first.trace b.atEnd.trace)

/-- An arrival whose store is the replaced activation's with the places the
transfer lists taken from the end. No later turn of that activation is meant. -/
structure Restores (b : TransferReturn R src env start prior) (a2 : ArrivalAt (R.setting src)) : Prop where
  same : b.calling.a1.sameBut a2
  replayed : ∀ v, b.calling.args v → CoversUnder (R.setting src) b.calling.state b.calling.a1 v →
    ReplayedWrites (callPlaces (R.setting src) b.calling.state b.calling.info v b.calling.a1.store)
      b.calling.a1 a2 b.atEnd.store

/-- The entries the transfer writes resolve (`ArgumentsMade.Resolves`). -/
def Resolves (b : TransferReturn R src env start prior) : Prop :=
  b.calling.Resolves b.entry b.store b.fresh.act b.passed

/-- The slots and lengths of the references the return's clauses read through
(`ArgumentsMade.Lengths`). -/
def Lengths (b : TransferReturn R src env start prior) : Prop :=
  ∀ a2, b.Restores a2 →
    b.calling.Lengths b.fresh.act b.passed b.view (OriginalReadAt b.first b.fresh.act b.atEnd.trace) b.atEnd.trace a2

/-- The writes stay apart in the store after them, and the lookups that place
them answer as before (`CallWriteApartAfter` of a call). -/
def WritesApart (b : TransferReturn R src env start prior) : Prop :=
  ∀ a2, b.Restores a2 → ∀ v, b.calling.args v →
    CoversUnder (R.setting src) b.calling.state b.calling.a1 v →
    (∀ w ∈ callPlaces (R.setting src) b.calling.state b.calling.info v b.calling.a1.store,
      PlaceApart b.calling.state a2 w.1 w.2 (atCall := true)) ∧
    lookupsKept b.calling.state b.calling.a1 a2
      (callPlaces (R.setting src) b.calling.state b.calling.info v b.calling.a1.store) = true

end TransferReturn

/-- What a statement of a returned call takes: what `ReturnsKeepStore` takes
of the entry and of the writes of a call, and what every part takes. -/
def AtBodyReturns (S : ∀ {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)},
    BodyReturn R src m prior → Prop) : Prop :=
  FramesAgree → ParametersReachStorage → CallPlacesLed → RowsPassArguments → EntryArgumentsApart →
    (BeforeReads fun R src env start m _ => SuppliedEntered (R := R) src env start m) → CallWritesApart →
    BeforeReads fun R src _ _ m prior => ∀ b : BodyReturn R src m prior, S b

/-- `AtBodyReturns` for a self-tail transfer whose call returned. -/
def AtTransferReturns (S : ∀ {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {prior : List (Machine SourcePt)},
    TransferReturn R src env start prior → Prop) : Prop :=
  FramesAgree → ParametersReachStorage → CallPlacesLed → RowsPassArguments → EntryArgumentsApart →
    (BeforeReads fun R src env start m _ => SuppliedEntered (R := R) src env start m) → CallWritesApart →
    BeforeReads fun R src env start _ prior => ∀ b : TransferReturn R src env start prior, S b

def SuppliedCallsKept : Prop := AtBodyReturns BodyReturn.SuppliedKept

/-- `argumentPlaces_of` (`ArgumentPlaces.lean`) proves it of a program with
`Reader.NoEntrySelections`, given the call table comparisons. -/
def ArgumentPlacesNamed : Prop := AtBodyReturns BodyReturn.ArgumentsWithin

def WrittenPartsResolve : Prop :=
  AtBodyReturns BodyReturn.Resolves ∧ AtTransferReturns TransferReturn.Resolves

def ShownPartsAlike : Prop := AtBodyReturns BodyReturn.ShownAlike

def LengthsFollowed : Prop :=
  AtBodyReturns BodyReturn.Lengths ∧ AtTransferReturns TransferReturn.Lengths

/-- `CallWritesApartAfter` for the transfers of a call, whose writes no later
turn of the replaced activation observes. -/
def TransferWritesApartAfter : Prop := AtTransferReturns TransferReturn.WritesApart

end Kernel.DescribeProof.Returns

namespace Kernel

open DescribeProof.Returns in
/-- The arguments and their separation are used at the first turn of the
callee. For a supplied body, read its entry witness at the earlier turn
that executed the return row. The statements before those are what the
proof takes that no work has proved. -/
def ReturnsKeepStore : Prop :=
  FramesAgree → ParametersReachStorage → CallPlacesLed →
  ArgumentPlacesNamed → WrittenPartsResolve → LengthsFollowed →
  RowsPassArguments → EntryArgumentsApart →
    (BeforeReads fun R src env start m _ => SuppliedEntered (R := R) src env start m) →
    OfCalls ReturnKeepsStore

open DescribeProof.Returns in
/-- #2189. The proof identifies the declaration of the frame that returned.
For source functions it establishes `ExitNamed`, `RouteFits` and `ExitSources`
at the exit. For a supplied definition the trusted guarantee applies from
the actual entry through the final row. `SuppliedReferencesValid` gives
validity at the two bindings read through, independently of the postconditions.
`ClosedStateHolds` gives the extra clauses of a close. A call that ended by
self-tail transfers (#2202) reads each transfer's call as returned, from the
last activation back to the first, so it takes what `ReturnsKeepStore` takes of
the store after a call and `TransferWritesApartAfter`. -/
def CalleesGuarantee : Prop :=
  FramesAgree → ParametersReachStorage → CallPlacesLed →
  WrittenPartsResolve → LengthsFollowed → TransferWritesApartAfter →
  JoinsReachTheirStarts → SuppliedReturnsReadThere →
    (BeforeReads fun R src env start m _ => SuppliedEntered (R := R) src env start m) → OfEntries ClosedStateHolds →
    OfCalls BodilessCallDescribed → OfCalls CalleeGuarantees

end Kernel
