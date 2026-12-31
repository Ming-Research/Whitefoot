module

public import Whitefoot.DescribeProof.PassedEntry
public import Whitefoot.DescribeProof.ClauseReads.Return
public import Whitefoot.DescribeProof.EntryRecords
public import Whitefoot.DescribeProof.Entries
public import Whitefoot.DescribeProof.Returns.Statements
public import Whitefoot.DescribeProof.Returns.Signature
public import Whitefoot.DescribeProof.ClauseReads.PassedAtEnd
public import Whitefoot.OwnProofs.ConstantsKept
public import Whitefoot.DescribeProof.InPlaceReturns

/-!
# The source of a reference read by a return clause

Use the caller's transfer at the argument evaluation, including for a
temporary reference. Only a read of the final store needs the path to
survive the body. Availability supplies a value at each of its targets.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

/-- Keep the continuation's own witnesses for the argument evaluation. -/
theorem continuation_arguments {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed} {m made : Machine SourcePt}
    {prior earlier : List (Machine SourcePt)} {s : StrandId} {act : ActId} {g : Frame SourcePt}
    {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
    {entry resume : SourcePt} {passed : List (String × Held)} {dests : List Place}
    {k : SPt} {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)} {inputs args : SValuation → Prop} {a1 : ArrivalAt (R.setting src)}
    (h : DescribePremises w permits src env start received) (covered : StepStaysCovered)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (passes : RowPassesArguments R src env start made earlier)
    (row : CallRow R src prior s act made earlier g strand store events (.call entry passed dests resume))
    (at_ : ArgumentsAt R src made earlier s g k before info after st inputs a1 args)
    (given : ArgumentsGiven R src made s g st before info (R.reading src made earlier s g) inputs store events
      (.call entry passed dests resume) a1 args) :
    CallEdges.Given (R.stateParams src) before info ∧
    (SPt.of g.point, before, info) ∈ (R.symbolic src).owedCalls ∧
    ArgumentsPassed R src st before info (R.reading src made earlier s g) inputs store entry passed a1 args ∧
    (st.applyAll before).WellFormed = true ∧ StoresFold a1 ∧
    ∃ v, args v ∧ CoversUnder (R.setting src) (st.applyAll before) a1 v := by
  have five := (InPlaceCalls.row_at_call (h.lands free so.execution) covered so row (by intros _ _ eq; cases eq)
    ⟨k, before, info, after, at_.into⟩).1
  obtain ⟨declared, owed⟩ := InPlaceCalls.continuation_given h.accepts h.reads at_.into five
  have gives := passes (so.before _ row.before) s g strand row.ready row.running st before info inputs at_.state
    owed at_.traced store events _ entry passed row.row (.inl ⟨dests, resume, rfl⟩) a1 args given
  have transfer := EntryRows.owed_transfer h.reads owed at_.state
  obtain ⟨well, folds, someValue⟩ := transfer_covers covered R src h.accepts h.reads h.laws h.sound
    (post := []) (by rw [List.append_nil]; exact transfer) at_.state (traced_run at_.traced) at_.taken
  exact ⟨declared, owed, gives, well, folds, someValue⟩

theorem CallInterval.stored {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {received : start.Formed} {s : StrandId} {made n next : Machine SourcePt} {earlier later : List (Machine SourcePt)}
    {strand y : Strand SourcePt} {store : Store} {entry : SourcePt} {passed : List (String × Held)}
    {k f : Frame SourcePt}
    (I : CallInterval R src env start received s made earlier strand store entry passed n later k next y f) :
    next.store = bindArgs store f.act passed := I.bound.stored

/-- Use the actual continuation even if another outgoing edge at this
point also describes a call. The event names the same callee for both. -/
theorem row_compared {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed} {m made : Machine SourcePt}
    {prior earlier : List (Machine SourcePt)} {s : StrandId} {act : ActId} {g : Frame SourcePt}
    {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
    {entry resume : SourcePt} {passed : List (String × Held)} {dests : List Place}
    {k : SPt} {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)} {inputs args : SValuation → Prop} {a1 : ArrivalAt (R.setting src)}
    (h : DescribePremises w permits src env start received) (covered : StepStaysCovered)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (passes : RowPassesArguments R src env start made earlier)
    (row : CallRow R src prior s act made earlier g strand store events (.call entry passed dests resume))
    (at_ : ArgumentsAt R src made earlier s g k before info after st inputs a1 args)
    (given : ArgumentsGiven R src made s g st before info (R.reading src made earlier s g) inputs store events
      (.call entry passed dests resume) a1 args)
    {lastFrame : Frame SourcePt} {rs : List Owned} {atEnd : Machine SourcePt}
    (ends : CalleeEnds R src prior s g.act earlier lastFrame rs atEnd)
    (entries : EveryDescribed EntryComparedApart)
    (supplied : SuppliedAt R src g.point entry passed →
      (∃ sig, R.SignatureOf src entry info.callee sig) ∧
      comparedApart (R.setting src) info.sig store (parameters lastFrame.act info passed) = true) :
    ArgumentsPassed R src st before info (R.reading src made earlier s g) inputs store entry passed a1 args ∧
    CallEdges.Given (R.stateParams src) before info ∧
    ((∃ fn ∈ (R.source src).fns, entry = entryOf fn ∧ info.callee = fn.name) ∨
      SuppliedAt R src g.point entry passed) ∧
    (∃ name i, (w.realization src).site lastFrame.point = some (name, i)) ∧
    (∃ sig, R.SignatureOf src entry info.callee sig) ∧
    (∀ cl tag, (cl, tag) ∈ info.returnClauses → ∀ u ∈ cl.readUses, info.capturedCount u = true →
      ∃ sig, R.SignatureOf src entry info.callee sig ∧ (sig.ranges.lookup u.root).isSome = true) ∧
    (∀ y, atEnd.strand? s = some y → ∀ x v, (x, v) ∈ passed →
      ∀ p ∈ heldPlaces v, KeptRoot s y.holding lastFrame.act p.root ∧
        ∀ d ∈ dests, store.get? d = none → d.overlaps p = false) ∧
    (passed.map Prod.fst).Nodup ∧
    (∃ under n later next y f, FrameReturns R src prior s under n later lastFrame rs atEnd ∧
      CallInterval R src env start received s made earlier strand store entry passed n later lastFrame next y f) ∧
    (∀ op, (R.setting src).rowOp info.callee = some op → ¬ R.InSource src lastFrame.point) ∧
      comparedApart (R.setting src) info.sig store (parameters lastFrame.act info passed) = true := by
  letI := R.bodyTypes src
  obtain ⟨declared, owed, gives, well, folds, someValue⟩ :=
    continuation_arguments h covered free so passes row at_ given
  obtain ⟨under, n, later, below, callers, returns, afterRow, frames, waits⟩ := ends.returns
  have reach := newest_reached (soFar_before so row.before).execution
  have same : ∀ y l, (y :: l) <:+ prior → ∀ g' : Frame SourcePt, Ready y s g' → g'.act = g.act →
      g'.readAct = g.readAct := by
    intro y l there g' now eq
    rw [Others.read_ready (h.lands free (soFar_before so there).execution) now,
      Others.read_ready (h.runsAt free reach).toLandsAt row.ready, eq]
  obtain ⟨next, step, path, segment⟩ := callee_segment so.execution (ClauseReads.direct_before (h.lands free so.execution) covered so)
    row returns afterRow frames waits same
  have firstSo := soFar_before so (segment.starts.trans returns.before)
  have ex := firstSo.execution
  have apart := entries R w permits src env start received h free next (made :: earlier) firstSo
  obtain ⟨owned, run⟩ := (h.runsAt free reach).owned
  obtain ⟨live, _, found, _, pending, mode, rest, stack⟩ := row.ready
  obtain rfl := Option.some.inj (row.running.symm.trans found)
  have running : RunningFrame (w.realized src env start received).code (w.realized src env start received).env
      made s strand g := ⟨reach, live, row.running, pending, mode, rest, stack⟩
  obtain ⟨i, j, b, node, ev, fa, ws, cb, boundary, here, body, atNode, last, called, enter, calleeBody, _, boundaryAt, _⟩ :=
    ClauseReads.call_sides h.static owned run running stack row.row
  have nextOwned := (h.runsAt free (newest_reached ex)).source
  have lastOwned := (h.runsAt free (newest_reached (soFar_before so returns.before).execution)).source
  have from_ : (w.realized src env start received).run.StepFrom made s strand next :=
    ⟨owned, run.agree, row.running, step, run.share, run, nextOwned.edge owned.2.2.1 (src := .strand s) step, step⟩
  have runPath := path.onRun (w.realized src env start received)
  have lastAct := CallWrites.callee_act from_ pending mode stack row.row here body atNode last called runPath
    lastOwned returns.running frames waits
  obtain ⟨_, begun, checked, clear, _⟩ :=
    CallWrites.call_checked_with_destinations from_ nextOwned pending mode stack row.row here body atNode last called
      calleeBody
  let id : ActId := (g.origin, (made.counts g.origin).acts)
  let f : Frame SourcePt := { point := entry, act := id, dests, origin := g.origin }
  obtain ⟨⟨_, y, found, still, going, stack'⟩, _⟩ := from_.callControl pending mode stack row.row
  simp only [Machine.afterRow_counts] at stack'
  have firstRun : RunningFrame (R.started src start received) env next s y f :=
    ⟨newest_reached ex, from_.callEnded pending mode stack row.row, found, still, going, _, stack'⟩
  have ready := ClauseReads.ready_of_running firstRun
  have fresh : ¬ FrameStep.Allocated made f.act := fun old => Nat.lt_irrefl _ old.1
  have absent : f.act ∉ made.store.acts := fun mem =>
    fresh ((FrameStep.inv_reaches reach (FrameStep.inv_start _)).acts _ mem)
  have bound : EntryRows.Bound next store f.act passed :=
    ⟨begun.stored, begun.distinct, StatementBindings.fresh_root (R := (w.realized src env start received).run)
      owned row.row absent, begun.valid⟩
  obtain ⟨arrives, first⟩ := EntryRows.fresh_arrival h free ex ready fresh
  have plain := Others.ready_plain (h.runsAt free reach) row.ready
  have begins : ∃ name, EntryCalls.EntryAt (R.params src) (R.source src) g.point entry name passed ∧
      EntryCalls.Gives R src g.point false name :=
    EntryCalls.row_begins_at h.accepts h.reads plain at_.state
      (EntryRows.source_begins (ph := 0) plain (by exact fun no => no) row.row)
  obtain ⟨name, origin, givesAt⟩ := begins
  -- For a count, recover the range mode from the boundary of this
  -- entering row. No separation or end-of-call validity is used.
  have counted : ∀ cl tag, (cl, tag) ∈ info.returnClauses → ∀ u ∈ cl.readUses,
      info.capturedCount u = true →
      ∃ sig, R.SignatureOf src entry info.callee sig ∧ (sig.ranges.lookup u.root).isSome = true := by
    intro cl tag hc u hu count
    obtain ⟨fn, mem, atEntry, _⟩ := CalleeNames.source_of_node h enter origin.forget
    have nodeName : fn.name = w.views.name fa :=
      (h.callees.functions entry fa 0 enter).source fn mem (by rw [atEntry]; exact (Formed.entry_point fn).1)
    have callee : info.callee = fn.name :=
      (h.callees.calls g.point i j b node ev fa ws here body atNode last called q before info after at_.into).trans
        nodeName.symm
    have actual : boundaryOf (R.functions src) fn.name = some boundary := by rw [nodeName]; exact boundaryAt
    obtain ⟨_, reading⟩ := h.callsRead
    obtain ⟨sig, entered, _, agreed⟩ := stateCallsAgree h.reads reading mem actual
    obtain ⟨d, dec, contract, ctx, _⟩ := ClauseReads.continuation_declared h.reads at_.into
    rw [callee] at dec
    have code := acceptedCodeFormed R src h.accepts h.reads
    have shape := ClauseReads.returnShape_of (ClauseReads.continuation_formed code at_.into at_.state)
    have views := agreed d dec (ClauseReads.entry_formed h.reads code mem entered)
    have params : info.sig.params = (d.sig fn.name).params := by
      unfold CallInfo.sig DeclaredFn.sig
      rw [ctx]
    obtain ⟨p, hp, pname, mode⟩ := ClauseReads.return_count_mode h.laws
      (fun x ty z hz => (h.reads.constants x ty z hz).1) shape views contract ctx params hc hu count
    refine ⟨sig, Or.inl ⟨fn, mem, atEntry, callee.symm, entered⟩, ?_⟩
    obtain ⟨tree, hd, prod, eq⟩ := h.reads.functions fn mem
    subst fn
    have written := (reading.boundary tree hd prod _ entered boundary actual).modes p hp
    rw [EntryRows.lookup_range, h.reads.rows.ranges tree hd prod _ entered, ← pname, ← written.2, mode]
    rfl
  have comparison : ((∃ fn ∈ (R.source src).fns, entry = entryOf fn ∧ info.callee = fn.name) ∨
      SuppliedAt R src g.point entry passed) ∧
      (∃ sig, R.SignatureOf src entry info.callee sig) ∧
      comparedApart (R.setting src) info.sig store (parameters lastFrame.act info passed) = true := by
    rcases origin with ⟨fn, mem, atEntry, _⟩ | ⟨offset, t, there, kind, eq, binds, token⟩
    · have nodeName : fn.name = w.views.name fa :=
        (h.callees.functions entry fa 0 enter).source fn mem (by rw [atEntry]; exact (Formed.entry_point fn).1)
      have callee : info.callee = fn.name := by
        have actual := h.callees.calls g.point i j b node ev fa ws here body atNode last called k before info after at_.into
        exact actual.trans nodeName.symm
      obtain ⟨sig, entrySig, _⟩ := h.reads.entry fn mem
      refine ⟨.inl ⟨fn, mem, atEntry, callee⟩, ⟨sig, .inl ⟨fn, mem, atEntry, callee.symm, entrySig⟩⟩, ?_⟩
      rw [lastAct]
      exact source_compared (fn := fn) (strand := strand) (g := g) (events := events)
        (c := .call entry passed dests resume) (inputs := inputs) h free ex apart bound
        ⟨⟨row.ready, row.running, row.row, .inl ⟨dests, resume, by rw [atEntry]⟩,
          .inl ⟨fn, mem, rfl, callee.symm⟩, at_.state, at_.traced, owed, declared, given, well, folds, someValue⟩,
          mem, callee⟩
        (by rw [← atEntry]; exact gives) ready arrives first atEntry
    obtain ⟨sig, ty, written, d, decl, found, agrees⟩ := h.declarations _ _ _ there
    obtain ⟨layout, first, missing⟩ := agrees.entered entry kind
    subst name
    suffices inst : SuppliedAt R src g.point entry passed from ⟨.inr inst, supplied inst⟩
    refine ⟨offset, t, sig, ty, written, d, there, kind, givesAt, decl, found, agrees,
      .inr ⟨t.name, ty, written, layout, first, decl⟩, ?_, binds, token⟩
    unfold Reader.InSource Source.has
    rw [missing]
    decide
  obtain ⟨alive, y', hy, _, noPending, mode', tailFrames⟩ := returns.ready
  obtain rfl := Option.some.inj (returns.running.symm.trans hy)
  have lastRun : RunningFrame (R.started src start received) env n s under lastFrame :=
    ⟨newest_reached (soFar_before so returns.before).execution, alive, returns.running, noPending, mode', tailFrames⟩
  obtain ⟨endStore, endEvents, ran, _⟩ := returns.row
  obtain ⟨offset, point⟩ := begun.point runPath lastOwned (Realized.run_running.mpr lastRun) ran lastAct
  refine ⟨gives, declared, comparison.1, ⟨_, _, h.runs.site lastFrame.point fa offset point⟩,
    comparison.2.1, counted, ?_, bound.distinct,
    ⟨under, n, later, next, y, f, returns, segment.starts, step, firstRun, rfl, lastAct, bound, fresh, path⟩,
    ?_, comparison.2.2⟩
  · intro y hy x v hx
    obtain ⟨_, _, _, endEq⟩ := returns.row
    rw [endEq, ExitOthers.afterRow_strand?] at hy
    rw [lastAct]
    exact passed_roots begun checked path lastOwned returns.ready.1 hy clear hx

  -- Use the node only for its chapter 9 name. Source membership comes
  -- from the lookup at the returning frame, never from the node.
  intro op hop source
  obtain ⟨fn, foundFn⟩ := Option.isSome_iff_exists.mp source
  have mem : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some foundFn
  have named : fn.name = lastFrame.point.fn := by
    simpa using List.find?_some (p := fun k : SourceFn => k.name == lastFrame.point.fn) foundFn
  have view : fn.name = w.views.name fa :=
    (h.callees.functions lastFrame.point fa offset point).source fn mem named.symm
  have actual := h.callees.calls g.point i j b node ev fa ws here body atNode last called k before info after at_.into
  have eq : info.callee = fn.name := actual.trans view.symm
  rw [eq, h.reads.rows.source fn mem] at hop
  cases hop

/-- Only return turns in the already executed prefix need a supplied
entry. The current arrival and its return conclusions play no role. -/
theorem earlier_entries {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)}
    (entered : BeforeReads fun R src env start n _ => SuppliedEntered (R := R) src env start n)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed) (typed : SourceRootsTyped)
    (others : OthersAndAtomic) (rows : RowTakesActs) (ways : EveryDescribed KeepsWays)
    (refs : ReferencesSelect) (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior) :
    ∀ n later, (n :: later) <:+ prior → SuppliedEntered (R := R) src env start n :=
  fun n later before => entered covered formed typed others rows ways refs R w permits src env start received
    h free n later (soFar_before so before)

/-- Instantiate the trusted row at the entry of this very call. -/
theorem supplied_table {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed} {made n next atEnd : Machine SourcePt}
    {prior earlier later : List (Machine SourcePt)} {s : StrandId} {strand y under : Strand SourcePt}
    {store : Store} {entry : SourcePt} {passed : List (String × Held)} {k f : Frame SourcePt} {rs : List Owned}
    {fn : String} {sig : EntrySig (R.setting src)} {ty : (R.setting src).Ty} {written : List (R.setting src).Ty}
    (h : DescribePremises w permits src env start received)
    (ret : FrameReturns R src prior s under n later k rs atEnd)
    (actual : CallInterval R src env start received s made earlier strand store entry passed n later k next y f)
    (inst : SuppliedRuns (R := R) src env start next s y f n s under k fn sig ty written) :
    R.SignatureOf src entry fn sig ∧
    rowExecuted (R.setting src) fn (R.enteredWith src sig next s f)
      { name := sig.contract.result, root := .binding k.act sig.contract.result, held := .owned (packResults rs), ty }
      (bindArgs store f.act passed) atEnd.store = true := by
  refine ⟨.inr ⟨ty, written, ?_, ?_, inst.declared⟩, ?_⟩
  · rw [← actual.point]
    exact inst.entry
  · rw [← actual.point]
    exact inst.first
  obtain ⟨out, evs, ran, rfl⟩ := ret.row
  rw [Machine.afterRow_store, ← actual.stored]
  exact h.tableRows _ _ _ _ _ _ _ _ _ _ _ _ inst out evs rs ran

/-- Use the calling row, even when the callee has no source entry point. -/
theorem selected_at_call {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed} {m made : Machine SourcePt}
    {prior earlier : List (Machine SourcePt)} {s : StrandId} {act : ActId} {g : Frame SourcePt}
    {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
    {entry resume : SourcePt} {passed : List (String × Held)} {dests : List Place}
    {k : SPt} {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)} {inputs args : SValuation → Prop} {a1 : ArrivalAt (R.setting src)}
    (h : DescribePremises w permits src env start received) (covered : StepStaysCovered)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (passes : RowPassesArguments R src env start made earlier)
    (selects : SelectsReferences R src env start made earlier)
    (row : CallRow R src prior s act made earlier g strand store events (.call entry passed dests resume))
    (at_ : ArgumentsAt R src made earlier s g k before info after st inputs a1 args)
    (given : ArgumentsGiven R src made s g st before info (R.reading src made earlier s g) inputs store events
      (.call entry passed dests resume) a1 args)
    {params : List (RootEntry (R.setting src).toRelSetting)}
    (values : ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
      ReturnArgs (R.setting src) (st.applyAll before) info v params) :
    info.valueAccesses = [] ∧ (st.applyAll before).WellFormed = true ∧ StoresFold a1 ∧
    (∃ v, args v ∧ CoversUnder (R.setting src) (st.applyAll before) a1 v) ∧
    (∀ sig, comparedApart (R.setting src) sig a1.store params =
      comparedApart (R.setting src) sig store params) ∧
    ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
    ∀ e ∈ params, ∀ r ty, info.refs.lookup e.name = some r → (R.setting src).referent e.ty = some ty →
      SelectedSource (R.setting src) (st.applyAll before) v a1.store r e.held ty ∧
        TargetKept (R.setting src) (st.applyAll before) v r := by
  obtain ⟨declared, owed, gives, well, folds, someValue⟩ :=
    continuation_arguments h covered free so passes row at_ given
  refine ⟨InPlaceCalls.accesses_none declared, well, folds, someValue, ?_,
    fun v hv cov => EntryRows.passed_selection h.static selects at_.state owed at_.traced
    at_.taken gives hv cov (values v hv cov)⟩
  obtain ⟨v, hv, cov⟩ := someValue
  intro sig
  refine comparison_at_call sig gives hv cov (values v hv cov) ?_
  intro x ty k hk
  have kept := ConstantsKept.execRow_consts strand.reach (Code.rowAt (R.code src) g.point g.act) row.row x
  exact ((StateProof.acts_keepConstants at_.taken hv).2.2 x ty k hk).symm.trans kept.symm

/-- The result binder cannot be the source of a referent. For an exit
read, keep the very target selected at entry, including its backing root. -/
theorem selection {σ : StateSetting} {st : State σ} {info : CallInfo σ} {v : SValuation}
    {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting} {a b : ArrivalAt σ}
    {value : Owned} (owned : result.held = .owned value)
    (initial : ∀ e ∈ params, ∀ r ty, info.refs.lookup e.name = some r → σ.referent e.ty = some ty →
      SelectedSource σ st v a.store r e.held ty ∧ TargetKept σ st v r)
    (keeps : ∀ e ∈ params, info.readsThrough e.name → σ.refValid b.history e.root = true →
      ∀ ty, σ.referent e.ty = some ty → (∀ p ∈ heldPlaces e.held, (ownedAt b.store p).isSome = true) →
      ∀ r, info.refs.lookup e.name = some r → st.readsTarget r = true →
      ∀ t, (st.targetsOf st.nodes.length r).filter (RefTarget.selected v (evalAll σ v st)) = [t] →
        targetAt σ st v a.store t e.held ty = true → targetAt σ st v b.store t e.held ty = true)
    {cl : Stated} {tag : Option String} (hc : (cl, tag) ∈ info.returnClauses)
    {u : ReadUse} (hu : u ∈ cl.readUses)
    (physical : info.capturedCount u = false)
    (available : u.available σ (returnFrame σ params result a.store b.store b.history)) :
    ReturnSelectionSource σ st info v (returnFrame σ params result a.store b.store b.history) u := by
  intro atEntry sel r refs reads
  unfold ReadUse.available at available
  rw [sel] at available
  obtain ⟨e, ty, w, look, valid, referent, content, shape, _⟩ := available
  have mem : e ∈ result :: params := List.mem_of_find?_eq_some look
  have name : e.name = u.root := by simpa using List.find?_some look
  rcases List.mem_cons.mp mem with eq | he
  · rw [eq, owned] at shape
    exact False.elim shape
  rw [← name] at refs
  obtain ⟨t, only, target⟩ := (initial e he r ty refs referent).1
  refine ⟨e, ty, look, referent, t, only, ?_⟩
  cases atEntry with
  | true => exact target
  | false =>
    refine keeps e he ⟨cl, tag, hc, u, hu, name.symm, (by rw [sel]; rfl), physical⟩ valid ty referent ?_
      r refs reads t only target
    intro p hp
    cases held : e.held with
    | ref q keys =>
      rw [held] at content hp
      obtain rfl := List.mem_singleton.mp hp
      exact Option.isSome_iff_exists.mpr ⟨w, content⟩
    | range base es keys =>
      rw [held] at shape hp
      obtain ⟨_, _, all⟩ := shape.2.2.1
      obtain ⟨v', at_, _⟩ := all p hp
      exact Option.isSome_iff_exists.mpr ⟨v', at_⟩
    | _ => rw [held] at hp; cases hp

end Kernel.DescribeProof.Returns
