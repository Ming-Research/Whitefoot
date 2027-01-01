module

public import Whitefoot.DescribeProof.ReturnEntry
public import Whitefoot.DescribeProof.SuppliedInterval
public import Whitefoot.DescribeProof.Returns.Ancestors
public import Whitefoot.DescribeProof.Returns.Covering
public import Whitefoot.DescribeProof.Returns.EntryNode
public import Whitefoot.DescribeProof.CallWriteApart
public import Whitefoot.DescribeProof.ClauseReads.Return
public import Whitefoot.DescribeProof.Returns.Reads
public import Whitefoot.DescribeProof.Returns.Selection
public import Whitefoot.DescribeProof.Returns.Shown
public import Whitefoot.DescribeProof.Returns.Source
public import Whitefoot.DescribeProof.Returns.TableStores
public import Whitefoot.DescribeProof.Returns.TableTransfer
public import Whitefoot.DescribeProof.Returns.Typed
public import Whitefoot.DescribeProof.Returns.WindowBefore
public import Whitefoot.DescribeProof.Returns.Written
public import Whitefoot.DescribeProof.WaysKept.Slots

/-!
# Combining the store and the argument facts of a body return

The arrival and its parameters are common to all valuations. The table
equations are needed only for a callee with an operation row. The source
of a clause read uses the entry copy, never the parameter's final value.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open StateProof.CallWrites (chosenTargets)

/-- Resolve every substituted write in the argument store. The empty list
is a successful resolution too. No returned store or separation is needed. -/
theorem resolved_writes {R : Reader} {src : SourceProgram}
    {st : State (R.setting src)} {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {a a1 : ArrivalAt (R.setting src)} {inputs args : SValuation → Prop} {store : Store}
    {entry : SourcePt} {passed : List (String × Held)} {sig : EntrySig (R.setting src)}
    {params : List (RootEntry (R.setting src).toRelSetting)}
    (laws : StateLaws (R.setting src))
    (gives : ArgumentsPassed R src st before info a inputs store entry passed a1 args)
    (well : (st.applyAll before).WellFormed = true) (formed : info.formedIn (st.applyAll before) = true)
    (signature : R.SignatureOf src entry info.callee sig)
    (values : ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
      ReturnArgs (R.setting src) (st.applyAll before) info v params)
    (initial : ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
      ∀ e ∈ params, ∀ r ty, info.refs.lookup e.name = some r → (R.setting src).referent e.ty = some ty →
        SelectedSource (R.setting src) (st.applyAll before) v a1.store r e.held ty ∧
          TargetKept (R.setting src) (st.applyAll before) v r)
    (resolve : ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
      ∀ x ∈ callWrites (R.setting src) info (st.applyAll before).canon,
        ∀ w ∈ (R.setting src).rowWrites info.callee, info.actualWrite (st.applyAll before).canon w = some x →
        ∀ e ∈ params, e.name = w.1 → ∀ t ty, (R.setting src).referent e.ty = some ty →
          chosenTargets (st.applyAll before) v x = [t] →
          targetAt (R.setting src) (st.applyAll before) v a1.store t e.held ty = true →
          ∀ sig, R.SignatureOf src entry info.callee sig → ∀ p,
          captureTyped (R.setting src) ty (sig.ranges.lookup e.name) a1.store p e.held = true →
          ∀ actual, captureContents a1.store e.held = some actual → captureContents store e.held = some actual →
          ResolveParts (st.applyAll before) v a1.store x t e.held ty actual) :
    ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
    ∀ x ∈ callWrites (R.setting src) info (st.applyAll before).canon,
    ∃ t qs, chosenTargets (st.applyAll before) v x = [t] ∧
      rowPlaces (R.setting src) (st.applyAll before) v a1.store x.1 t x.2 = some qs := by
  intro v hv cov x hx
  obtain ⟨w, hw, act, e, he, name, r, ref, eq, t, ty, refers, tp, held, only, target, content, type⟩ :=
    write_target well formed (values v hv cov) hx (initial v hv cov)
  rw [eq] at held tp
  obtain ⟨_, captured, same⟩ := gives.references v hv cov e.name r e.held e.ty ty ref held tp refers
  obtain ⟨p, typedCapture⟩ := captured sig signature
  obtain ⟨typedAt, actual, here, there⟩ := write_capture typedCapture same
  have parts := resolve v hv cov x hx w hw act e he name t ty refers only target sig signature p typedAt
    actual here there
  obtain ⟨qs, resolved⟩ := (parts.written laws content cov target typedAt here).resolve
    (written_ordinary formed hx only) only content type here
  exact ⟨t, qs, only, resolved⟩

/-- What a clause reads as the count of a range its caller passed comes from
the argument itself. Neither the store the call leaves nor a history enters. -/
theorem count_sources {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed}
    {st : State (R.setting src)} {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {a a1 : ArrivalAt (R.setting src)} {inputs args : SValuation → Prop} {store finish : Store}
    {entry : SourcePt} {passed : List (String × Held)} {params : List (RootEntry (R.setting src).toRelSetting)}
    {result : RootEntry (R.setting src).toRelSetting} {view : (R.setting src).History} {v : SValuation}
    (h : DescribePremises w permits src env start received)
    (formed : info.formedIn (st.applyAll before) = true)
    (gives : ArgumentsPassed R src st before info a inputs store entry passed a1 args)
    (hv : args v) (cov : CoversUnder (R.setting src) (st.applyAll before) a1 v)
    (values : ReturnArgs (R.setting src) (st.applyAll before) info v params)
    (initial : ∀ e ∈ params, ∀ r ty, info.refs.lookup e.name = some r → (R.setting src).referent e.ty = some ty →
      SelectedSource (R.setting src) (st.applyAll before) v a1.store r e.held ty ∧
        TargetKept (R.setting src) (st.applyAll before) v r)
    (ranged : ∀ cl tag, (cl, tag) ∈ info.returnClauses → ∀ u ∈ cl.readUses, info.capturedCount u = true →
      ∃ sig, R.SignatureOf src entry info.callee sig ∧ (sig.ranges.lookup u.root).isSome = true)
    (counted : ∀ e ∈ params, e.held.counted) (named : result.name = info.contract.result) :
    let frame := returnFrame (R.setting src) params result a1.store finish view
    ∀ cl tag, (cl, tag) ∈ info.returnClauses → ∀ use ∈ cl.readUses, info.capturedCount use = true →
      ReturnReadSource (R.setting src) (st.applyAll before) info v frame use ∧
        use.root ∈ info.contract.params ∧ use.CountAvailable (R.setting src) frame := by
  intro frame cl tag hc use mem physical
  have plain : ∀ x ty z, (R.setting src).constant x = some (ty, z) → (R.setting src).referent ty = none :=
    fun x ty z hz => (h.reads.constants x ty z hz).1
  refine ClauseReads.return_count_source h.laws plain (ClauseReads.returnShape_of formed) formed
    values named hc mem physical ?_
  intro e he name ty ref _
  obtain ⟨entrySig, signed, run⟩ := ranged cl tag hc use mem physical
  rw [← name] at run
  obtain ⟨mode, modeAt⟩ := Option.isSome_iff_exists.mp run
  rcases (values.2.2 e he).2 with ⟨_, w, _, owned, _⟩ | ⟨r, _, lookup, held, tp, _, _⟩
  · exact False.elim ((ClauseReads.parameter_held formed values he).2 (by rw [ref]; rfl) w owned)
  obtain ⟨_, captured, same⟩ := gives.references v hv cov e.name r e.held e.ty ty lookup held tp ref
  obtain ⟨p, cap⟩ := captured entrySig signed
  rw [modeAt] at cap
  refine ⟨⟨p, mode, EntryFrame.captured_agree (fun q hq => (same q hq).symm) cap⟩, ?_,
    fun r hr _ => (initial e he r ty hr ref).1⟩
  intro b es ks eq
  have fits := counted e he
  rw [eq] at fits
  exact ClauseReads.count_held h.reads.counts h.laws fits

/-- Both kinds of body give one set of edits for all valuations. The
source case reads the parameters at the first callee turn. The supplied
case uses its local edit proof at the same resolution of every write. -/
theorem listed_edits {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed} {m made : Machine SourcePt}
    {prior earlier : List (Machine SourcePt)} {s : StrandId} {act : ActId} {g k : Frame SourcePt}
    {strand under : Strand SourcePt} {store : Store} {events : List RowEvent}
    {entry resume : SourcePt} {passed : List (String × Held)} {dests : List Place}
    {q : SPt} {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)} {rs : List Owned} {atEnd : Machine SourcePt}
    {inputs args : SValuation → Prop} {a1 : ArrivalAt (R.setting src)}
    (h : DescribePremises w permits src env start received)
    (rowsPass : RowsPassArguments) (covered : RunsCovered) (codeFormed : AcceptedCodeFormed)
    (rootsTyped : SourceRootsTyped) (others : OthersAndAtomic) (rowsTake : RowTakesActs)
    (ways : EveryDescribed KeepsWays) (references : ReferencesSelect)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (row : CallRow R src prior s act made earlier g strand store events (.call entry passed dests resume))
    (at_ : ArgumentsAt R src made earlier s g q before info after st inputs a1 args)
    (given : ArgumentsGiven R src made s g st before info (R.reading src made earlier s g) inputs store events
      (.call entry passed dests resume) a1 args)
    (declared : CallEdges.Given (R.stateParams src) before info)
    (gives : ArgumentsPassed R src st before info (R.reading src made earlier s g) inputs store entry passed a1 args)
    (origin : (∃ fn ∈ (R.source src).fns, entry = entryOf fn ∧ info.callee = fn.name) ∨
      SuppliedAt R src g.point entry passed)
    (site : ∃ name i, (w.realization src).site k.point = some (name, i))
    (interval : ∃ y n later next z f, FrameReturns R src prior s y n later k rs atEnd ∧
      f.act = (g.origin, (made.counts g.origin).acts) ∧
      CallInterval R src env start received s made earlier strand store entry passed n later k next z f)
    (well : (st.applyAll before).WellFormed = true)
    (formed : info.formedIn (st.applyAll before) = true)
    (values : ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
      ReturnArgs (R.setting src) (st.applyAll before) info v (parameters (g.origin, (made.counts g.origin).acts) info passed))
    (one : ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
      ∀ x ∈ callWrites (R.setting src) info (st.applyAll before).canon,
      ∃ t qs, chosenTargets (st.applyAll before) v x = [t] ∧
        rowPlaces (R.setting src) (st.applyAll before) v a1.store x.1 t x.2 = some qs)
    {last : Nat}
    (source : letI := R.bodyTypes src
      let ms := turn m prior
      (∃ fn i, (w.realization src).site k.point = some (fn, i)) →
        SourceInterval w src env start received ms prior.length earlier.length last s under k
          (g.origin, (made.counts g.origin).acts) info.callee store passed ∧
        CallProof.KeptOutside (KeptRoot s under.holding k.act)
          (fun d => (StandsUnderRow (R.started src start received) env (R.functions src) (w.realization src)
            (ms (earlier.length + 1)) (g.origin, (made.counts g.origin).acts) d ∧
            ParentsThere (ms (earlier.length + 1)).store d) ∧
            KeptRoot s under.holding k.act d.root ∧ ∀ x, d.root ≠ .constant x)
          (a1.store.emptied ((Control.call entry passed dests resume).vacated store)) atEnd.store)
    (suppliedEdits : SuppliedAt R src g.point entry passed →
      ∃ D : Place → Prop, (∀ d, D d → KeptRoot s under.holding k.act d.root) ∧
        (∀ d, D d → ∀ x, d.root ≠ .constant x) ∧
        CallProof.KeptOutside (KeptRoot s under.holding k.act) D
          (a1.store.emptied ((Control.call entry passed dests resume).vacated store)) atEnd.store ∧
        ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
          (∀ x ∈ callWrites (R.setting src) info (st.applyAll before).canon,
            ∃ t qs, chosenTargets (st.applyAll before) v x = [t] ∧
              rowPlaces (R.setting src) (st.applyAll before) v a1.store x.1 t x.2 = some qs) →
          ListedAt D (st.applyAll before) info a1 v) :
    ∃ D : Place → Prop, (∀ d, D d → KeptRoot s under.holding k.act d.root) ∧
      (∀ d, D d → ∀ x, d.root ≠ .constant x) ∧
      CallProof.KeptOutside (KeptRoot s under.holding k.act) D
        (a1.store.emptied ((Control.call entry passed dests resume).vacated store)) atEnd.store ∧
      ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
        ListedAt D (st.applyAll before) info a1 v := by
  letI := R.bodyTypes src
  rcases origin with ⟨fn, mem, point, callee⟩ | inst
  · obtain ⟨I, edits⟩ := source site
    obtain ⟨entrySig, found, _⟩ := h.reads.entry fn mem
    refine ⟨_, ?_, ?_, edits, ?_⟩
    · exact fun _ hd => hd.2.1
    · exact fun _ hd => hd.2.2
    intro v hv cov
    have reads : EntryReadings (R.started src start received) env (R.functions src) (w.realization src)
        (turn m prior (earlier.length + 1)) (g.origin, (made.counts g.origin).acts) entrySig
        (parameters (g.origin, (made.counts g.origin).acts) info passed) := by
      obtain ⟨_, n, later, next, _, _, ret, born, actual⟩ := interval
      have eq : turn m prior (earlier.length + 1) = next :=
        turn_eq ((actual.prefixOfReturn.trans ret.before).trans (List.suffix_cons m prior))
      rw [eq, ← born]
      exact entry_readings rowsPass covered codeFormed rootsTyped others rowsTake ways references h free so row at_
        given ret.before actual mem point callee found
    exact I.listed h mem point callee found declared gives well formed hv cov
      (values v hv cov) (one v hv cov) reads
  obtain ⟨D, inside, mutableRoot, edits, listed⟩ := suppliedEdits inst
  exact ⟨D, inside, mutableRoot, edits, fun v hv cov => listed v hv cov (one v hv cov)⟩

theorem body_kept {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed} {m made : Machine SourcePt}
    {prior earlier : List (Machine SourcePt)} {s : StrandId} {f g k : Frame SourcePt}
    {strand under : Strand SourcePt} {store : Store} {events : List RowEvent}
    {entry resume : SourcePt} {passed : List (String × Held)} {dests : List Place}
    {q : SPt} {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)} {rs : List Owned} {atEnd : Machine SourcePt}
    {inputs args : SValuation → Prop} {a1 : ArrivalAt (R.setting src)}
    (h : DescribePremises w permits src env start received)
    (rowsPass : RowsPassArguments) (covered : RunsCovered) (codeFormed : AcceptedCodeFormed)
    (rootsTyped : SourceRootsTyped) (others : OthersAndAtomic) (rowsTake : RowTakesActs)
    (ways : EveryDescribed KeepsWays) (references : ReferencesSelect)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (passes : RowPassesArguments R src env start made earlier)
    (selects : SelectsReferences R src env start made earlier)
    (apart : CallWriteApart R src env start m prior)
    (ready : Ready m s f) (arrived : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events (.call entry passed dests resume))
    (at_ : ArgumentsAt R src made earlier s g q before info after st inputs a1 args)
    (given : ArgumentsGiven R src made s g st before info (R.reading src made earlier s g) inputs store events
      (.call entry passed dests resume) a1 args)
    (ends : CalleeEnds R src prior s g.act earlier k rs atEnd)
    (running : atEnd.strand? s = some under)
    (entries : EveryDescribed EntryComparedApart)
    (supplied : SuppliedAt R src g.point entry passed →
      (∃ sig, R.SignatureOf src entry info.callee sig) ∧
      comparedApart (R.setting src) info.sig store (parameters (g.origin, (made.counts g.origin).acts) info passed) = true)
    (frames : FramesAgree) (reach : ParametersReachStorage)
    {last : Nat}
    (source : letI := R.bodyTypes src
      let ms := turn m prior
      (∃ fn i, (w.realization src).site k.point = some (fn, i)) →
        SourceInterval w src env start received ms prior.length earlier.length last s under k
          (g.origin, (made.counts g.origin).acts) info.callee store passed ∧
        CallProof.KeptOutside (KeptRoot s under.holding k.act)
          (fun d => (StandsUnderRow (R.started src start received) env (R.functions src) (w.realization src)
            (ms (earlier.length + 1)) (g.origin, (made.counts g.origin).acts) d ∧
            ParentsThere (ms (earlier.length + 1)).store d) ∧
            KeptRoot s under.holding k.act d.root ∧ ∀ x, d.root ≠ .constant x)
          (a1.store.emptied ((Control.call entry passed dests resume).vacated store)) atEnd.store)
    (suppliedEdits : SuppliedAt R src g.point entry passed →
      ∃ D : Place → Prop, (∀ d, D d → KeptRoot s under.holding k.act d.root) ∧
        (∀ d, D d → ∀ x, d.root ≠ .constant x) ∧
        CallProof.KeptOutside (KeptRoot s under.holding k.act) D
          (a1.store.emptied ((Control.call entry passed dests resume).vacated store)) atEnd.store ∧
        ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
          (∀ x ∈ callWrites (R.setting src) info (st.applyAll before).canon,
            ∃ t qs, chosenTargets (st.applyAll before) v x = [t] ∧
              rowPlaces (R.setting src) (st.applyAll before) v a1.store x.1 t x.2 = some qs) →
          ListedAt D (st.applyAll before) info a1 v)
    (led : CallLed R src env start made earlier)
    (resolve : ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
      ∀ x ∈ callWrites (R.setting src) info (st.applyAll before).canon,
        ∀ w ∈ (R.setting src).rowWrites info.callee, info.actualWrite (st.applyAll before).canon w = some x →
        ∀ e ∈ parameters (g.origin, (made.counts g.origin).acts) info passed, e.name = w.1 → ∀ t ty, (R.setting src).referent e.ty = some ty →
          chosenTargets (st.applyAll before) v x = [t] →
          targetAt (R.setting src) (st.applyAll before) v a1.store t e.held ty = true →
          ∀ sig, R.SignatureOf src entry info.callee sig → ∀ p,
          captureTyped (R.setting src) ty (sig.ranges.lookup e.name) a1.store p e.held = true →
          ∀ actual, captureContents a1.store e.held = some actual → captureContents store e.held = some actual →
          ResolveParts (st.applyAll before) v a1.store x t e.held ty actual)
    (shown : ∀ {D : Place → Prop} a2, Restored R src (m :: prior) s made earlier g store events (.call entry passed dests resume)
      k.act D (st.applyAll before) info passed args a1 a2 atEnd →
      ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
      PartialObservations (st.applyAll before) v a1 a2
        (callPlaces (R.setting src) (st.applyAll before) info v a1.store))
    (layout : ∀ {D : Place → Prop} a2, Restored R src (m :: prior) s made earlier g store events (.call entry passed dests resume)
      k.act D (st.applyAll before) info passed args a1 a2 atEnd →
      ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
      ∀ e ∈ parameters (g.origin, (made.counts g.origin).acts) info passed, info.readsThrough e.name →
        (R.setting src).refValid (ClauseReads.bodyHistory R src (m :: prior) made earlier g k atEnd) e.root = true →
        ∀ ty, (R.setting src).referent e.ty = some ty → (∀ p ∈ heldPlaces e.held, (ownedAt a2.store p).isSome = true) →
        ∀ r, info.refs.lookup e.name = some r → (st.applyAll before).readsTarget r = true →
        ∀ t, ((st.applyAll before).targetsOf (st.applyAll before).nodes.length r).filter
          (RefTarget.selected v (evalAll (R.setting src) v (st.applyAll before))) = [t] →
          targetAt (R.setting src) (st.applyAll before) v a1.store t e.held ty = true →
          (t.entriesLength = true → targetAt (R.setting src) (st.applyAll before) v a2.store t e.held ty = true) ∧
          ∀ (p : Place) (a b : Owned) (el tp : (R.setting src).Ty) (path : SPath) (r : Path),
            WaysKept.WalkOrigin (st.applyAll before) v t p el path →
            ownedAt a1.store p = some a → ownedAt a2.store p = some b → WaysKept.LiesAlong e.held (p.below r) →
            walkPath (R.setting src) (contentIndex (evalAll (R.setting src) v (st.applyAll before))) a el path =
              some (r, tp) →
            ∀ i, OriginalRead prior s made earlier g atEnd.trace e.name e.held i →
            ∀ (u : Path) (storage : (R.setting src).Ty) (c d : Owned) (z : Int) (n : Nat),
              TypeLeads (R.setting src) (tagsIn a) el u storage → a.at? u = some c → b.at? u = some d →
              ((R.setting src).element storage).isSome = true → (R.setting src).slot storage c z = some n →
              (u ++ (R.setting src).toRelSetting.slotPath storage n) <+: r →
              (∀ path ∈ (R.setting src).layoutSupport storage c (.slot z), c.at? path = d.at? path) ∧
              WaysKept.LengthChange (R.setting src) atEnd.trace i (.binding (g.origin, (made.counts g.origin).acts) (entryName e.name)) e.held
                (p.below (u ++ (R.setting src).toRelSetting.slotPath storage n)) storage c d z)
    (within : ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
      PassedWithin (st.applyAll before) info v) :
    ∃ a2, BodyKept R src (m :: prior) s made earlier g store events (.call entry passed dests resume) (st.applyAll before)
      info a1 args a2 (parameters (g.origin, (made.counts g.origin).acts) info passed) (bodyResult info k.act rs) atEnd k rs := by
  letI := R.bodyTypes src
  obtain ⟨⟨declared, owed, gives, well, folds, ⟨u, hu, cu⟩⟩, origin, site, ⟨sig, signature⟩, countMode, roots, distinct, interval, outside, compared⟩ :=
    row_compared h covered free so passes row at_ given ends entries supplied
  have values : ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
      ReturnArgs (R.setting src) (st.applyAll before) info v (parameters (g.origin, (made.counts g.origin).acts) info passed) :=
    fun v hv cov => return_args (g.origin, (made.counts g.origin).acts) distinct (given.2.2.2.2.2 v hv cov)
  have accesses := InPlaceCalls.accesses_none declared
  obtain ⟨sameComparison, initial⟩ := selected_at_call h selects row at_ owed gives hu cu values
  have formed := ClauseReads.continuation_formed (acceptedCodeFormed R src h.accepts h.reads) at_.into at_.state
  have one := resolved_writes h.laws gives well formed signature values initial resolve
  have parents : ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
      ∀ w ∈ callPlaces (R.setting src) (st.applyAll before) info v a1.store,
        KeptRoot s under.holding k.act w.2.root ∧
        (∀ d ∈ (Control.call entry passed dests resume).vacated store, d.overlaps w.2 = false) ∧
        ∀ i < w.2.path.length,
        ParentAt a1.store ⟨w.2.root, w.2.path.take i⟩ := by
    intro v hv cov
    apply call_parents h.laws cov
    intro x hx c hc p hp
    obtain ⟨_, _, _, e, he, _, r, ty, ref, eq, refers, tp, held⟩ :=
      write_argument formed (values v hv cov) hx
    have canon := StateProof.Growing.canon_of_has well (StateProof.has_of_tyOf tp)
    rw [canon, held] at hc
    cases hc
    rw [eq] at held tp
    obtain ⟨_, captured, same⟩ := gives.references v hv cov e.name r e.held e.ty ty ref held tp refers
    obtain ⟨_, typedCapture⟩ := captured sig signature
    obtain ⟨_, found⟩ := EntryFrame.captured_present typedCapture p hp
    obtain ⟨root, clear⟩ := roots under running e.name e.held
      ((at_entry (info := info) (passed := passed) (g.origin, (made.counts g.origin).acts)).2 e he) p hp
    refine ⟨root, ?_, ?_⟩
    · intro d hd
      change d ∈ dests.filter (fun x => (store.get? x).isNone) at hd
      obtain ⟨dest, empty⟩ := List.mem_filter.mp hd
      exact clear d dest (Option.isNone_iff_eq_none.mp empty)
    unfold ownedAt
    rw [same p hp, found]
    rfl
  have separate : ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
      let ws := callPlaces (R.setting src) (st.applyAll before) info v a1.store
      ∀ x ∈ ws, ∀ y ∈ ws, y.2.covers x.2 = true → y.1 = x.1 := by
    intro v hv cov
    have auth := (apart s f ready arrived made earlier g strand store events _ row q before info after st
      inputs a1 args at_ v hv cov).1
    exact covering_at_call (f := f) h frames reach covered free so row at_ hv cov fun z hz => (auth z hz).1
  obtain ⟨D, inside, mutableRoot, edits, listed⟩ :=
    listed_edits (under := under) h rowsPass covered codeFormed rootsTyped others rowsTake ways references
      free so row at_ given declared gives origin site interval well formed values one source suppliedEdits
  obtain ⟨away, a2, restored⟩ := arrival (m := m) (made := made) (events := events) (g := g) (args := args)
    (st := st.applyAll before) (a1 := a1) (info := info) (entry := entry) (resume := resume) (passed := passed)
    (dests := dests) (store := store) ends running inside mutableRoot
    ⟨u, hu, cu⟩ edits separate parents listed
  refine ⟨a2, ?_⟩
  -- A table row's operation runs no body that could transfer, so its one activation returns.
  have lastAct : ∀ op, (R.setting src).rowOp info.callee = some op → k.act = (g.origin, (made.counts g.origin).acts) := by
    intro op hop
    obtain ⟨_, library⟩ := table_entry h.reads origin signature hop
    obtain ⟨_, _, _, _, _, returns, lt, stack, waits⟩ := ends.returns
    obtain ⟨_, _, _, _, _, same, initial, _⟩ :=
      EntryRows.returned_entry h free library so row returns lt stack waits
    exact same.symm.trans initial
  have viewed : ∀ op, (R.setting src).rowOp info.callee = some op →
      ClauseReads.bodyHistory R src (m :: prior) made earlier g k atEnd = a2.history := by
    intro op hop
    show R.history src (ClauseReads.contractHistory _ k.act _ atEnd.trace) = _
    rw [ClauseReads.contractHistory, ite_eq_left (lastAct op hop)]
    exact restored.history.symm
  have table : ∀ op, (R.setting src).rowOp info.callee = some op →
      ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
        rowExecuted (R.setting src) info.callee (parameters (g.origin, (made.counts g.origin).acts) info passed)
          (bodyResult info k.act rs) a1.store a2.store = true ∧
        rowAgrees (R.setting src) (st.applyAll before) info v a1
          { a2 with history := ClauseReads.bodyHistory R src (m :: prior) made earlier g k atEnd }
          (parameters (g.origin, (made.counts g.origin).acts) info passed) = true := by
    intro op hop
    have rootsEq : parameters k.act info passed = parameters (g.origin, (made.counts g.origin).acts) info passed := by
      rw [lastAct op hop]
    rw [viewed op hop, ← rootsEq]
    have values : ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
        ReturnArgs (R.setting src) (st.applyAll before) info v (parameters k.act info passed) := by
      rw [rootsEq]
      exact values
    have initial : ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
        ∀ e ∈ parameters k.act info passed, ∀ r ty, info.refs.lookup e.name = some r →
          (R.setting src).referent e.ty = some ty →
          SelectedSource (R.setting src) (st.applyAll before) v a1.store r e.held ty ∧
            TargetKept (R.setting src) (st.applyAll before) v r := by
      rw [rootsEq]
      exact initial
    obtain ⟨last, n, later, next, y, first, ret, firstAct, actual⟩ := interval
    have firstSo := soFar_before so (actual.prefixOfReturn.trans ret.before)
    have atEntry := entries R w permits src env start received h free next (made :: earlier) firstSo
    obtain ⟨names, library⟩ := table_entry h.reads origin signature hop
    have passedTo : EntryRows.PassedTo R src made earlier s g strand store events (.call entry passed dests resume)
        entry passed st before info inputs a1 args :=
      ⟨row.ready, row.running, row.row, .inl ⟨dests, resume, rfl⟩, names, at_.state, at_.traced,
        owed, declared, given, well, folds, u, hu, cu⟩
    obtain ⟨actualSig, ty, written, signed, inst, _⟩ := EntryRows.supplied_return h free
      (soFar_before so ret.before).execution actual.prefixOfReturn selects atEntry actual.bound
      (f := first) (caller := s) (g := g) (strand := strand) (events := events)
      (c := .call entry passed dests resume) (st := st) (before := before) (info := info)
      (inputs := inputs) (a1 := a1) (values := args) (by rw [actual.point]; exact passedTo) (by rw [actual.point]; exact gives)
      (ClauseReads.ready_of_running actual.running) actual.running.2.2.1 actual.fresh
      (by rw [actual.point]; exact library) ret ((lastAct op hop).trans firstAct.symm)
      (outside op hop)
    obtain ⟨matched, executed⟩ := supplied_table h ret actual inst
    rw [actual.point] at signed
    have readyAt := ClauseReads.ready_of_running actual.running
    obtain ⟨arrives, fresh⟩ := EntryRows.fresh_arrival h free firstSo.execution readyAt actual.fresh
    have members := (at_entry (info := info) (passed := passed) k.act).2
    obtain ⟨arrivedAt, held⟩ := EntryRows.passed_arrived (h.lands free firstSo.execution)
      firstSo.execution actual.bound.received passedTo gives readyAt arrives fresh signed hu cu (values u hu cu) members
    have same := table_entry_stores (s := a1.store) firstSo.execution arrives fresh signed.entered (values u hu cu) arrivedAt held
    rw [← actual.stored] at executed
    have ran : rowExecuted (R.setting src) info.callee (parameters k.act info passed)
        (bodyResult info k.act rs) a1.store a2.store = true := by
      refine same.executed hop rfl (restored.kept under running) ?_ executed
      intro p hp
      obtain ⟨e, he, here⟩ := window_held hp
      obtain ⟨root, clear⟩ := roots under running e.name e.held (members e he) p here
      refine ⟨root, ?_⟩
      intro d hd
      change d ∈ dests.filter (fun x => (store.get? x).isNone) at hd
      obtain ⟨dest, empty⟩ := List.mem_filter.mp hd
      exact clear d dest (Option.isNone_iff_eq_none.mp empty)
    intro v hv cov
    refine ⟨ran, ?_⟩
    let caller : BodyReturn R src m prior :=
      ⟨s, f, made, earlier, g, strand, store, events, entry, passed, dests, resume, q, before, info,
        after, st, inputs, a1, args, k, under, rs, atEnd, ready, arrived, row, at_, given, ends, running⟩
    exact suppliedTableTransfer R w permits src env start received h free m prior so s f.readAct
      made earlier g strand store events entry passed dests resume row q before info after st inputs a1 args
      at_ given k rs atEnd ends last n later ret next y first actual gives selects passedTo op hop
      actualSig ty written inst matched signed.entered.same executed same v hv cov
      ⟨well, formed, values v hv cov, initial v hv cov, one v hv cov⟩
      (caller.window_values h covered free so hv cov hop) (within v hv cov) a2 (by rw [rootsEq]; exact restored.taken v hv cov) restored.kept ran
  have taken := restored.taken
  have kept := restored.kept
  have typed : StoreTyped (R.setting src) (st.applyAll before) a2 := by
    obtain ⟨last, lookups, _⟩ := (apart s f ready arrived made earlier g strand store events _ row q before info after
      st inputs a1 args at_ u hu cu).2 a2 _ _ (taken u hu cu)
    refine taken_typed (under := under) h covered free so frames reach led row at_ given.2.2.2.2.1 gives ends
      (roots under running) well hu cu (taken u hu cu) edits (listed u hu cu) (values u hu cu)
      (fun x hx => ?_) (separate u hu cu)
      (fun z hz => StateProof.CallWrites.PhysicalApart.of_place (last z hz)) lookups
    obtain ⟨t, _, only, _⟩ := one u hu cu x hx
    exact ⟨t, only⟩
  have places := read_places h (acceptedCodeFormed R src h.accepts h.reads) free so.execution
    row at_.into
    at_.state ends running
  have beforeVacant : ∀ d, (∀ x ∈ (Control.call entry passed dests resume).vacated store, x.overlaps d = false) →
      a1.store.get? d = store.get? d := by
    intro d off
    refine given.2.2.2.2.1.1 d ?_
    intro x hx gone
    exact off x (List.mem_filter.mpr ⟨hx, by rw [gone]; rfl⟩)
  let view := ClauseReads.bodyHistory R src (m :: prior) made earlier g k atEnd
  let frame := returnFrame (R.setting src) (parameters (g.origin, (made.counts g.origin).acts) info passed)
    (bodyResult info k.act rs) a1.store a2.store view
  have countSource : ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
      ∀ cl tag, (cl, tag) ∈ info.returnClauses → ∀ use ∈ cl.readUses, info.capturedCount use = true →
        ReturnReadSource (R.setting src) (st.applyAll before) info v frame use ∧
          use.root ∈ info.contract.params ∧ use.CountAvailable (R.setting src) frame := by
    refine fun v hv cov => count_sources h formed gives hv cov (values v hv cov) (initial v hv cov) countMode
      (fun e he => ?_) rfl
    obtain ⟨_, _, _, next, _, first, _, _, step⟩ := interval
    have arg := (at_entry (info := info) (passed := passed) (g.origin, (made.counts g.origin).acts)).2 e he
    have atStart : next.store.root? (.binding first.act e.name) = some e.held := by
      rw [step.stored]
      exact bindArgs_lookup store first.act passed distinct arg
    exact h.ownership.counted free next step.running.1 ⟨_, []⟩ e.held ((Store.get?_root _ _).trans atStart)
  refine { same := restored.same
           given := values
           call := ?_
           ended := (taken u hu cu).ended
           history := restored.history
           reads := reads_of_emptied (info := info) (params := parameters (g.origin, (made.counts g.origin).acts) info passed) (kept under running)
             fun e he read p hp => ⟨(places e he read).1 p (List.mem_append_left _ hp), (places e he read).2.1 p hp⟩
           written := fun v hv cov => (taken v hv cov).taken
           saved := restored.saved
           tabled := viewed
           counts := ReturnCounts.viewed fun cl tag hc use mem yes => (countSource u hu cu cl tag hc use mem yes).2
           ends := ends
           returned := rfl
           named := ⟨rfl, rfl⟩
           kept := kept }
  intro v hv cov available
  have checked : callCompared (R.setting src) (st.applyAll before) info v a1.store
      (parameters (g.origin, (made.counts g.origin).acts) info passed) = true := by
    unfold callCompared
    rw [accesses]
    exact (sameComparison _).trans compared
  refine returned apart ready arrived row at_ hv cov view (fun op hop => table op hop v hv cov) (taken v hv cov)
    checked (one v hv cov) (shown_alike h.laws cov (CallWriteApart.formed_roots formed) (shown a2 restored v hv cov)) typed
    (fun x ty z hz => (folds x ty z hz).1) ?_
  intro cl tag hc use mem
  cases physical : info.capturedCount use with
  | true => exact (countSource v hv cov cl tag hc use mem physical).1
  | false =>
  refine Or.inl ⟨available cl tag hc use mem physical, ?_⟩
  refine selection (a := a1) (b := { a2 with history := view }) (result := bodyResult info k.act rs) (value := packResults rs) rfl (initial v hv cov) ?_ hc mem physical (available cl tag hc use mem physical)
  intro e he read valid ty referent present r refs used t only target
  obtain ⟨roots, _, machine, i, original⟩ := places e he read
  have heads := heads_after restored.replayed away beforeVacant (kept under running) roots machine
  obtain ⟨number, slots⟩ := layout a2 restored v hv cov e he read valid ty referent present r refs used t only target
  cases entries : t.entriesLength with
  | true => exact number entries
  | false =>
  refine heads.target_from (fun p hp _ => present p hp) ?_ entries target
  intro p a b el tp path suffix origin _ _ here there along walked
  have kept : WaysKept.Unconsumed atEnd.trace i (.binding (g.origin, (made.counts g.origin).acts) (entryName e.name)) e.held := by
    obtain ⟨_, _, _, _, _, _, bound, selection⟩ := original
    exact WaysKept.unconsumed_of_selection selection bound
  exact WaysKept.slots_of_unconsumed h.laws kept heads here there along
    (slots p a b el tp path suffix origin here there along walked i original)

end Kernel.DescribeProof.Returns
