module

public import Whitefoot.RowActsStatements.Writes
public import Whitefoot.DescribeStatements.References

@[expose] public section


namespace Kernel

/-! ## What the ownership views say of the storage a row's acts reach -/

/-- The physical path of one write reaches its place. For a compared
write to a prefix with the same shapes and position values, the matching state entry supplies its
places. Merely sharing a shorter prefix does not ask for a lookup. -/
structure CallWriteReached {σ : StateSetting} {T : Type} [DecidableEq T] (tc : TypeCells T) (rt : Root → Option T)
    (val : Valuation) (st : State σ) (a : ArrivalAt σ) (root : String) (d : FormalReads) (body : Body T)
    (compared : List (Bool × CodePath)) (resolve : CodePath → Option (Loc T))
    (x : Sel) (ts : List (StepR T)) (p : Place) : Prop where
  reaches : CallReaches tc rt val a.store (RegionReads.Shaped tc) x ts p
  found : ∀ ver ty t h k, st.rootVer root = some ver → st.tyOf ver = some ty →
    (d.parameter, t, BindMode.ref) ∈ body.params → a.capture d = some h → ∀ row ∈ d.writes,
    let eval := frozenIndex st a.entry (a.inputs d) d
    ∀ us, SameShapes (ts.take k) us → SamePositions val val (ts.take k) us →
    RegionReads.CallEntryMatches σ tc compared resolve d eval val ty t row us →
      (row.reached.places σ (fun x => eval (.name x)) ty h (captureContents a.store h)).isSome = true

/-- At most one of the roots a state observes no referent at, and whose names stand
for referents, is at a store root. Such a root is the state of an object an atomic
statement opened. Two names of one statement can be of one object, whose state
settles once [SHARE-2]. -/
def OpenedOnce {σ : StateSetting} (st : State σ) (a : ArrivalAt σ) (r : Root) : Prop :=
  ∀ x ∈ st.roots, ∀ y ∈ st.roots, st.formal? x.1 = none → st.formal? y.1 = none →
    referentBinding x.1 ≠ none → referentBinding y.1 ≠ none → ∀ p q, a.place x.1 = some p → a.place y.1 = some q →
      p.root = r → q.root = r → x.1 = y.1

/-- A path the node `n` contributes to write at a parameter stands in the store `now` and
selects a place around `p`, as `ParametersReach.reached` has it of an act's write. -/
def WritePath (R : Reader) (w : Witness R) (src : SourceProgram) (made : Machine SourcePt) (g : Frame SourcePt)
    (view : BodyView R.BodyTy) (n : Nat) (o : OverlapAt R.BodyTy) (now : Store) (parameter : String) (p : Place) : Prop :=
  ∃ y ∈ nodeContributes (R.functions src) view n, y.write = true ∧ y.path.root = .refParam parameter ∧
    o.stepwise y.path = true ∧
    ∃ l x X, o.resolve y.path = some l ∧ rootSel made.store g.act (.refParam parameter) = some x ∧
      (∀ k, StepR.measure k ∉ l.known.steps) ∧
      StandsFrom (R.cells src) (w.callVal made g) now x l.known.steps X ∧
      VariantsHeld (R.cells src) (w.callVal made g) now x l.known.steps ∧
      FitsAlong (R.cells src) (w.callVal made g) now (RegionReads.Shaped (R.cells src)) x l.known.steps ∧
      ∃ z ∈ X.places, z.covers p = true

/-- The row of frame `f` ends with a call whose result the caller writes back through a
reference, and `p` is the place that write selects where the call's arguments are
evaluated, at the arrival `a` in the state `st`; `t` is the target of the reference.

Only an in-place update is such a row [OP-12], and it has read the place before it
evaluates its other arguments. The target of any other assignment is evaluated after the
call [SET-1]. The result of a call that ends its row waits in a slot of its own, and the
row that assigns it is the next one, whose write `ParametersReach.reached` speaks of. So is
that of a call made in place, after which the same row goes on (`EdgeFrom.called`). -/
def ResultThrough (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt))
    (s : StrandId) (f : Frame SourcePt) (st : State (R.setting src)) (a : ArrivalAt (R.setting src))
    (v : SValuation) (t : RefTarget) (p : Place) : Prop :=
  ∃ strand store events ctl start before info after st0 held ref path what ver,
    m.strand? s = some strand ∧
    execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events ctl ∧
    ctl.pendingDest ≠ [] ∧
    SymCode.into (R.symbolic src) start = .continuation (SPt.of f.point) before info after ∧
    R.stateAt src (SPt.of f.point) = some st0 ∧ st = st0.applyAll before ∧
    OnEdge R src m prior s f [] st a held ∧ held v ∧ CoversUnder (R.setting src) st a v ∧
    .through ref path what ver ∈ after ∧
    t ∈ st.targetsOf st.nodes.length ref ∧ t.selected v (evalAll (R.setting src) v st) = true ∧
    throughPlace (R.setting src) st v a.store ref t path = some p

/-- What chapters 7 and 9 say of the storage the reference parameters of a running
frame lead to, at the machine that runs its row and at each arrival part of the way
along an edge from there. `fn` is chapter 9's function, `n` its node with the
answers `o`, `body` chapter 7's body, and `rt` the types of the roots of the store.

- `entered`: the machine's store holds, where the activation keeps what the parameter
  was passed, the reference the parameter held as the activation was entered.
- `positions`: a position of a parameter's regions, which the state reads of the
  entry arguments (`frozenIndex`), has the value of the symbol chapter 9's path has
  there, where it has a value.
- `evaluated`: each position of a parameter's row has a natural number as its value,
  and no region of the parameter has a name for a position without one: a position is an
  argument of the call, or what a requirement reads through it. Where a read of a range
  clause selects no slot, the position has no value, and the region a step below every
  offset (`keptStep`).
- `referents`: what a parameter leads to has the type the parameter's type gives, and
  the values below it are whole (`ParametersTyped`).
- `placed`: an act writes at a place that has a type.
- `reached`: a write through a reference to storage of the parameter `d` lies under
  a path the node contributes to write at that parameter, which stands in the store
  before the write.
- `called`: so does each place a call of the row writes of the parameter's storage
  (`callPlaces`), where the arguments are evaluated, with the path read as the call
  reaches it (`CallReaches`), a final interval cut at the present length. The state
  finds the places of the matching written entries of the caller's row, read so
  too (`CallWriteReached`). Every continuation is included, for source, library
  and host functions alike.
- `owned`: what is written through a reference is an owned value, since no reference
  refers to a place for another [TYPE-8].
- `rooted`: a state that an act declares a binding in has the parameters its
  observations read still, with their versions at entry (`State.formalsRooted`), as the
  formation of a write asks.
- `opened`: what the record of the activation has for the root of a state that an
  atomic statement opened is the state of an object.
- `writtenOnce`: an object's state that an act writes in has one name alone. Of the
  objects a statement names, one may change more than once, and the block writes no
  other: two names of one object are of a state that settles once, which changes by a
  function of the host module alone [SHARE-2, TYPE-12].
- `calledOnce`: so has one that a call of the row writes in.
- `writtenBack`: a place of the parameter `d` that the result of the row's call goes to
  (`ResultThrough`) has a type and lies under a path the node contributes to write at that
  parameter, which stands in the store the arguments are evaluated in, as `placed` and
  `reached` say of an act's write. The arms of each enum along the path are the ones the
  store holds there. Chapter 9 compares a path as far as its steps are known, so a path
  listed for the write need not say this by itself.
- `writtenBackOnce`: an object's state that such a result goes to has one name alone.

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
  referents : RegionReads.ParametersTyped (R.cells src) rt m.store f.act body.params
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
  called : ∀ start before info after st0 a held,
    SymCode.into (R.symbolic src) start = .continuation (SPt.of f.point) before info after →
    R.stateAt src (SPt.of f.point) = some st0 → OnEdge R src m prior s f [] (st0.applyAll before) a held → ∀ v,
    held v → CoversUnder (R.setting src) (st0.applyAll before) a v →
      ∀ z ∈ callPlaces (R.setting src) (st0.applyAll before) info v a.store, ∀ d,
        (st0.applyAll before).formal? z.1 = some d →
        ∃ y ∈ nodeContributes (R.functions src) b n, y.write = true ∧ y.path.root = .refParam d.parameter ∧
          o.stepwise y.path = true ∧
          ∃ l x, o.resolve y.path = some l ∧ rootSel m.store f.act (.refParam d.parameter) = some x ∧
            letI := R.bodyTypes src
            CallWriteReached (R.cells src) rt (w.callVal m f) (st0.applyAll before) a z.1 d body
              (comparedCovers fn.boundary) o.resolve x l.known.steps z.2
  owned : ∀ ref path what ver st a held, OnEdge R src m prior s f [.through ref path what ver] st a held → ∀ v,
    held v → CoversUnder (R.setting src) st a v → ∀ p h, WrittenAt st v a p (some h) (.through ref path what ver) →
      ∃ x, h = .owned x
  rooted : ∀ y root x ver st a held, OnEdge R src m prior s f [.declare y root x ver] st a held →
    st.formalsRooted = true
  opened : ∀ w, R.recordsOf src (m :: prior) = some w → ∀ record, w.get (recordKey s f) = some record →
    ∀ r p, record.opened.lookup r = some p → ∃ o, p = { root := .state o, path := [] }
  writtenOnce : ∀ act st a held, OnEdge R src m prior s f [act] st a held → ∀ v, held v →
    CoversUnder (R.setting src) st a v → ∀ p h, WrittenAt st v a p h act → OpenedOnce st a p.root
  calledOnce : ∀ start before info after st0 a held,
    SymCode.into (R.symbolic src) start = .continuation (SPt.of f.point) before info after →
    R.stateAt src (SPt.of f.point) = some st0 → OnEdge R src m prior s f [] (st0.applyAll before) a held → ∀ v,
    held v → CoversUnder (R.setting src) (st0.applyAll before) a v →
      ∀ z ∈ callPlaces (R.setting src) (st0.applyAll before) info v a.store,
        OpenedOnce (st0.applyAll before) a z.2.root
  writtenBack : ∀ st a v t p, ResultThrough R src m prior s f st a v t p → ∀ d, st.formal? t.root = some d →
    (RowEdit.addressTy (R.cells src) a.store rt p).isSome = true ∧ WritePath R w src m f b n o a.store d.parameter p
  writtenBackOnce : ∀ st a v t p, ResultThrough R src m prior s f st a v t p → OpenedOnce st a p.root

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

/-- At the actual prefix of either transfer of a row, a valid held
reference with known places selects one target. Its condition names
inputs the current state records, including after an in-place call. -/
def SelectsReferencesOnEdge (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ s f acts st a held, OnEdge R src m prior s f acts st a held →
    ∀ v, held v → CoversUnder (R.setting src) st a v →
    ∀ ref h t ty, contentIn (evalAll (R.setting src) v st) (st.canon ref) = some h →
      st.tyOf (st.canon ref) = some t → (R.setting src).referent t = some ty →
      st.placesKnown ref = true → heldReferenceValid st a v ref = true → st.holdersOf ref ≠ [] →
      SelectedSource (R.setting src) st v a.store ref h ty ∧ TargetKept (R.setting src) st v ref

/-- The store types the referent of a valid binding before the next acts of
the row. In particular, when an assignment calls an operation and then reads
its target's subscript [SET-1], `OnEdge` starts the second transfer at
`callContinuation` with the history of the evaluation and the valuation
given by `FromCall`. Only the prefix up to the read has to be taken. -/
def TypesReferentsOnEdge (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ s f acts st a held, OnEdge R src m prior s f acts st a held →
    ∀ v, held v → CoversUnder (R.setting src) st a v →
    ∀ root ver p h t ty, (root, ver) ∈ st.roots → a.place root = some p →
      (R.setting src).refValid a.history p.root = true →
      contentIn (evalAll (R.setting src) v st) ver = some h →
      st.tyOf ver = some t → (R.setting src).referent t = some ty →
      st.placesKnown ver = true → ReferentThere (R.setting src) a.store ty h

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
      TemporaryResolves (R.setting src) st v a ref →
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
  RunsCovered → AcceptedCodeFormed → EveryDescribed KeepsWays → ReferencesSelect → EveryDescribed WritesLed

end Kernel
