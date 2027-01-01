module

public import Whitefoot.DescribeProof.CalleeNames
public import Whitefoot.DescribeProof.Returns.Body
public import Whitefoot.DescribeProof.Returns.ObservationResult
public import Whitefoot.DescribeProof.Returns.TransferArguments

/-!
# A self transfer's call, read in the replaced activation's terms [CALL-6]

The replaced activation never runs again, so nothing here says it resumes. From
the store in which it read the arguments and the last row at its depth, which
returned, `transfer_kept` builds the store its own contract is read in: the
places the transfer lists come from the end, and the others stay. The places a
clause reads through are older than the activation and are the end's there.
What the clauses may read comes from the selection and its validity, and never
from a postcondition.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open StateProof.CallWrites (chosenTargets)

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
  {env : Env} {start : EntryStart} {received : start.Formed}
  {W : CallWrites.Ongoing (w.realized src env start received).run} {n m v a b next top atEnd : Machine SourcePt}
  {whole hist later earlier prior since : List (Machine SourcePt)} {st z under : Strand SourcePt}
  {old g h : Frame SourcePt} {k : Nat} {store : Store} {events : List RowEvent}
  {args : List (String × Held)} {rel : List (Place × (Owned → List ObjId))} {rs : List Owned}
  {q : SPt} {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
  {σ : State (R.setting src)} {inputs values : SValuation → Prop} {a1 : ArrivalAt (R.setting src)}

/-- A transfer's row passes its arguments to the source function the new
activation runs, which its continuation names. -/
theorem Replacement.passed (pr : DescribePremises w permits src env start received)
    (covered : RunsCovered) (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m earlier)
    (passes : RowPassesArguments R src env start m earlier)
    (P : Replacement w src env start received W whole m v earlier a prior st old z g k store events args rel)
    (at_ : ArgumentsAt R src m earlier W.call.strand old q before info after σ inputs a1 values)
    (described : R.Described src env start (m :: earlier))
    (given : ArgumentsGiven R src m W.call.strand old σ before info (R.reading src m earlier W.call.strand old) inputs
      store events (.tail g.point args rel) a1 values) :
    ∃ fn, g.point = entryOf fn ∧
      EntryRows.Passed R src m earlier W.call.strand old st store events (.tail g.point args rel) fn args σ before
        info inputs a1 values ∧
      ArgumentsPassed R src σ before info (R.reading src m earlier W.call.strand old) inputs store g.point args a1
        values := by
  have plain := Others.ready_plain (pr.runsAt free (newest_reached so.execution)) P.row.ready
  have five : (SPt.of old.point).phase ≠ 5 := by
    intro eq
    have eq : old.point.phase = 5 := by
      rw [SPt.of_plain plain] at eq
      exact eq
    have ran : execRow st.reach (Code.rowAt (R.code src) old.point old.act) m.store [] =
        .ok store events (.tail g.point args rel) := P.row.ran
    rw [InPlaceCalls.source_at_join plain eq] at ran
    obtain ⟨_, _, no⟩ := InPlaceCalls.sourceRow_joins eq ran
    cases no
  obtain ⟨declared, owed⟩ := InPlaceCalls.continuation_given pr.accepts pr.reads at_.into five
  have gives := passes described W.call.strand old st P.row.ready P.row.found σ before info inputs at_.state owed
    at_.traced store events _ g.point args P.row.ran (.inr (.inr ⟨rel, rfl⟩)) a1 values given
  have transfer := EntryRows.owed_transfer pr.reads owed at_.state
  obtain ⟨well, folds, someValue⟩ := transfer_covers covered R src pr.accepts pr.reads pr.laws pr.sound
    (post := []) (by rw [List.append_nil]; exact transfer) at_.state (traced_run at_.traced) at_.taken
  obtain ⟨entry, enters, names, _⟩ := EntryRows.owed_row pr.accepts pr.reads plain at_.state owed P.row.ran
    (args := args) rfl
  have same : entry = g.point := by
    rcases enters with ⟨_, _, no⟩ | ⟨_, _, _, no⟩ | ⟨_, eq⟩
    · cases no
    · cases no
    · cases eq
      rfl
  rw [same] at names
  obtain ⟨fn, mem, point, callee⟩ := CalleeNames.source_of_node pr P.node names
  exact ⟨fn, point, ⟨⟨P.row.ready, P.row.found, P.row.ran, .inr (.inr ⟨rel, by rw [point]⟩),
    .inl ⟨fn, mem, rfl, callee⟩, at_.state, at_.traced, owed, declared, given, well, folds, someValue⟩,
    mem, callee.symm⟩, gives⟩

/-- What the end of a transfer's call gives the replaced activation: `a1` is
the arrival its arguments were read at, `a2` the one its own clauses are read in,
and `view` the history that the new activation's clauses are. `call` is
`CallReturned` but for what the clauses' reads hold, as in `StoreKept`. -/
structure TransferKept (R : Reader) (src : SourceProgram) (a : Machine SourcePt) (act last : ActId) (Z : Root → Prop)
    (store : Store) (atEnd : Machine SourcePt) (st : State (R.setting src)) (info : CallInfo (R.setting src))
    (a1 : ArrivalAt (R.setting src)) (values : SValuation → Prop) (a2 : ArrivalAt (R.setting src))
    (view history : (R.setting src).History)
    (params : List (RootEntry (R.setting src).toRelSetting)) (result : RootEntry (R.setting src).toRelSetting) :
    Prop where
  same : a1.sameBut a2
  history : a2.history = history
  given : ∀ v, values v → CoversUnder (R.setting src) st a1 v → ReturnArgs (R.setting src) st info v params
  call : ∀ v, values v → CoversUnder (R.setting src) st a1 v →
    (∀ cl tag, (cl, tag) ∈ info.returnClauses → ∀ u ∈ cl.readUses, info.capturedCount u = false →
      u.available (R.setting src) (returnFrame (R.setting src) params result a1.store a2.store view)) →
    CallReturned (R.setting src) st info v a1 { a2 with history := view } params result
  counts : ReturnCounts (R.setting src) info (returnFrame (R.setting src) params result a1.store a2.store view)
  stored : a1.store = store
  kept : ∀ p : Place, Z p.root → a2.store.get? p = atEnd.store.get? p
  away : ∀ p : Place, ¬ Z p.root → a2.store.get? p = a1.store.get? p
  reads : ∀ e ∈ params, info.readsThrough e.name → ReadKept R src a act last Z store atEnd.store atEnd.trace e

theorem transfer_kept (pr : DescribePremises w permits src env start received)
    (rowsPass : RowsPassArguments) (covered : RunsCovered) (codeFormed : AcceptedCodeFormed)
    (rootsTyped : SourceRootsTyped) (others : OthersAndAtomic) (rowsTake : RowTakesActs)
    (ways : EveryDescribed KeepsWays) (references : ReferencesSelect)
    (frames : FramesAgree) (reach : ParametersReachStorage) (led : CallPlacesLed)
    (argsApart : EntryArgumentsApart)
    (entered : BeforeReads fun R src env start m _ => SuppliedEntered (R := R) src env start m)
    (writes : CallWritesApart) (resolve : WrittenPartsResolve) (lengths : LengthsFollowed)
    (apartAfter : TransferWritesApartAfter)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received top hist)
    (ret : FrameReturns R src hist W.call.strand under n later h rs atEnd)
    (within : (next :: n :: later) <:+ (top :: hist))
    (step : stepBy (R.started src start received) env n W.call.strand = some next)
    (level : under.frames = h :: W.below)
    (P : Replacement w src env start received W (n :: later) m v earlier a (b :: since) st old z g k store events
      args rel)
    (full : AboveIn W.call.strand W.call.depth v m earlier (n :: later))
    (rest : AboveIn W.call.strand W.call.depth a b since (n :: later))
    (current : W.At m) (began : W.first.val = W.call.act.2)
    (at_ : ArgumentsAt R src m earlier W.call.strand old q before info after σ inputs a1 values)
    (given : ArgumentsGiven R src m W.call.strand old σ before info (R.reading src m earlier W.call.strand old) inputs
      store events (.tail g.point args rel) a1 values)
    (history : (R.setting src).History) :
    ∃ fn ∈ (R.source src).fns, g.point = entryOf fn ∧ info.callee = fn.name ∧
      EntryRows.Passed R src m earlier W.call.strand old st store events (.tail g.point args rel) fn args σ before
        info inputs a1 values ∧
      ArgumentsPassed R src σ before info (R.reading src m earlier W.call.strand old) inputs store g.point args a1
        values ∧
      ∃ a2, TransferKept R src a g.act h.act W.Old store atEnd (σ.applyAll before) info a1 values a2
        (R.history src (ClauseReads.contractHistory g.act h.act a.trace atEnd.trace)) history
        (parameters g.act info args) (bodyResult info h.act rs) := by
  letI := R.bodyTypes src
  have inner := ret.before
  have subA : (a :: b :: since) <:+ hist := P.within.trans inner
  have subM : (m :: earlier) <:+ hist := ((List.suffix_cons _ _).trans (P.starts.trans P.within)).trans inner
  have soN := soFar_before so inner
  have soA := soFar_before so subA
  have soM := soFar_before so subM
  have exN := soN.execution
  have exA := soA.execution
  have reachM := newest_reached soM.execution
  obtain ⟨fn, point, handed, gives⟩ := P.passed pr covered free soM
    (rowsPass covered codeFormed rootsTyped others rowsTake R w permits src env start received pr free m earlier soM)
    at_ (so.before _ subM) given
  have mem := handed.mem
  have callee := handed.callee
  refine ⟨fn, mem, point, callee, handed, gives, ?_⟩
  have declared := handed.given
  have well := handed.wellFormed
  have folds := handed.folds
  obtain ⟨u, hu, cu⟩ := handed.covers
  have gives' : ArgumentsPassed R src σ before info (R.reading src m earlier W.call.strand old) inputs store
      (entryOf fn) args a1 values := by
    rw [← point]
    exact gives
  have stores : a1.store = store := given.2.2.2.2.1
  have distinct : (args.map Prod.fst).Nodup := P.received.bindings.distinct
  have returned : ∀ (act : ActId) v, values v → CoversUnder (R.setting src) (σ.applyAll before) a1 v →
      ReturnArgs (R.setting src) (σ.applyAll before) info v (parameters act info args) :=
    fun act v hv cov => return_args act distinct (given.2.2.2.2.2 v hv cov)
  have params := returned g.act
  have once : (info.ctx.params.map (·.1)).Nodup := by
    rw [← (params u hu cu).1, List.map_map]
    exact (List.nodup_cons.mp (params u hu cu).2.1).2
  have initial := fun v hv cov => EntryRows.passed_selection pr.static
    (references covered codeFormed ways R w permits src env start received pr free m earlier soM)
    at_.state handed.owed at_.traced at_.taken gives hv cov (params v hv cov)
  have formed := ClauseReads.continuation_formed (codeFormed R src pr.accepts pr.reads) at_.into at_.state
  obtain ⟨sig, entrySig, _⟩ := pr.reads.entry fn mem
  have signature : R.SignatureOf src g.point info.callee sig := .inl ⟨fn, mem, point, callee.symm, entrySig⟩
  have seg : AboveIn W.call.strand W.below.length v m earlier (n :: later) := by
    rw [current.depth]
    exact full
  have freshAct : g.act = (old.act.1, (m.counts old.act.1).acts) := by
    rw [P.act, P.outgoing, P.transfer.1]
  let B : TransferReturn R src env start hist :=
    { calling := { s := W.call.strand, made := m, earlier, g := old, q, before, info, after, st := σ, inputs, a1,
                   args := values, ready := P.row.ready, at_ }
      strand := st, callers := W.below, store, events, entry := g.point, passed := args, rel, next := v, first := a
      since := b :: since, begun := z, fresh := g, under, n, later, k := h, rs, atEnd
      row := ⟨P.row.ready, P.row.found, P.row.frames, P.row.ran⟩
      given, segment := seg, act := freshAct, point := rfl, dests := P.dests
      installed := ⟨received, P.made.2.2.2.1, P.clearing⟩, starts := P.starts, within := P.within
      ready := ClauseReads.ready_of_running P.first, unready := P.unready exA, found := P.first.2.2.1
      frames := P.top, returns := ret, level }
  have parts := resolve.2 frames reach led rowsPass argsApart entered writes covered codeFormed rootsTyped others
    rowsTake ways references R w permits src env start received pr free top hist so B
  have words := lengths.2 frames reach led rowsPass argsApart entered writes covered codeFormed rootsTyped others
    rowsTake ways references R w permits src env start received pr free top hist so B
  have lastApart := apartAfter frames reach led rowsPass argsApart entered writes covered codeFormed rootsTyped others
    rowsTake ways references R w permits src env start received pr free top hist so B
  obtain ⟨out, evs, ran, endAt⟩ := ret.row
  have ended : atEnd.store = out := by rw [endAt, Machine.afterRow_store]
  have run : RunningFrame (R.started src start received) env n W.call.strand under h := by
    obtain ⟨live, _, found, _, pending, mode, frames⟩ := ret.ready
    obtain rfl := Option.some.inj (ret.running.symm.trans found)
    exact ⟨newest_reached exN, live, ret.running, pending, mode, frames⟩
  have L : LastRow w src env start received W a b since n later under h out evs (.ret rs) :=
    ⟨rest, run, level, ran, rfl⟩
  have typed : ∀ v, values v → CoversUnder (R.setting src) (σ.applyAll before) a1 v →
      ∀ e ∈ parameters g.act info args, (e.name, e.ty) ∈ info.ctx.params := by
    intro v hv cov e he
    rw [← (params v hv cov).1]
    exact List.mem_map.mpr ⟨e, he, rfl⟩
  have passedTo := (at_entry (info := info) (passed := args) g.act).2
  have one := resolved_writes pr.laws gives well formed signature params initial parts
  have parents : ∀ v, values v → CoversUnder (R.setting src) (σ.applyAll before) a1 v →
      ∀ w ∈ callPlaces (R.setting src) (σ.applyAll before) info v a1.store,
        W.Old w.2.root ∧ ∀ i < w.2.path.length, ParentAt a1.store ⟨w.2.root, w.2.path.take i⟩ := by
    intro v hv cov w hw
    have result := call_parents (Z := W.Old) (vacant := []) (info := info) pr.laws cov ?_ w hw
    · exact ⟨result.1, result.2.2⟩
    intro x hx c hc p hp
    obtain ⟨_, _, _, e, he, _, r, ty, ref, eq, refers, tp, held⟩ := write_argument formed (params v hv cov) hx
    have canon := StateProof.Growing.canon_of_has well (StateProof.has_of_tyOf tp)
    rw [canon, held] at hc
    cases hc
    rw [eq] at held tp
    obtain ⟨_, captured, same⟩ := gives.references v hv cov e.name r e.held e.ty ty ref held tp refers
    obtain ⟨_, typedCapture⟩ := captured sig signature
    obtain ⟨_, found⟩ := EntryFrame.captured_present typedCapture p hp
    refine ⟨P.reference_old pr free current began mem point callee at_.into (typed v hv cov e he) refers (passedTo e he) p hp,
      fun _ no => (List.not_mem_nil no).elim, ?_⟩
    unfold ownedAt
    rw [same p hp, found]
    rfl
  have auth := fun v hv cov => CallWriteApart.apart_at_arguments (v := v) pr frames reach covered codeFormed free soM
    P.row.ready at_ hv cov
  have separate : ∀ v, values v → CoversUnder (R.setting src) (σ.applyAll before) a1 v →
      ∀ x ∈ callPlaces (R.setting src) (σ.applyAll before) info v a1.store,
      ∀ y ∈ callPlaces (R.setting src) (σ.applyAll before) info v a1.store,
        y.2.covers x.2 = true → y.1 = x.1 := by
    obtain ⟨outside, on, _, _, _, _, _, _, _, _, K⟩ :=
      CallWriteApart.facts_at_arguments pr frames reach covered codeFormed free soM P.row.ready at_
    intro v hv cov
    exact covering_root K outside at_.into at_.state on (fun r => .inl (congrFun at_.place r)) hv cov
      (CallWriteApart.formed_roots formed) fun z hz => (auth v hv cov z hz).1
  obtain ⟨arrives, first⟩ := EntryRows.unready_arrival pr free exA (ClauseReads.ready_of_running P.first) (P.unready exA)
  have reads := passed_readings rowsPass covered codeFormed rootsTyped others rowsTake ways references pr free soA handed
    gives' P.first point distinct P.received arrives first entrySig
  have edits := replacement_edits pr free so.execution so.inOrder within P full run step ran
  rw [← stores] at edits
  have listed := fun v hv cov => replacement_listed (val := v) pr free so.execution so.inOrder inner P full current mem
    point callee entrySig declared gives well formed hv cov (params v hv cov) (one v hv cov) reads
  obtain ⟨a2, same, recorded, kept, keptAt, away, replayed, taken⟩ := tail_replay (args := values) history
    (fun _ hd => hd.2.1) (fun _ hd => hd.2.2) edits separate parents listed
  have taken' : ∀ v, values v → CoversUnder (R.setting src) (σ.applyAll before) a1 v →
      ReplayedWrites (callPlaces (R.setting src) (σ.applyAll before) info v a1.store) a1 a2 atEnd.store := by
    rw [ended]
    exact taken
  have restored : B.Restores a2 := ⟨same, taken'⟩
  have places := P.read_places pr free exN L current began mem point callee at_.into at_.state once
  have storeTyped : StoreTyped (R.setting src) (σ.applyAll before) a2 := by
    obtain ⟨last, lookups⟩ := lastApart a2 restored u hu cu
    refine replay_typed pr covered free soM frames reach
      (led covered codeFormed ways references R w permits src env start received pr free m earlier soM)
      P.row.ready at_ gives ?_ well hu cu (taken u hu cu) (returned _ u hu cu) (fun x hx => ?_)
      (separate u hu cu) (fun z hz => StateProof.CallWrites.PhysicalApart.of_place (last z hz)) lookups
    · intro x region written ty rty param refers c passed
      exact tail_part pr.static stores kept
        (P.written pr free exN L current mem point callee at_.into written param refers passed)
        fun p hp => P.reference_old pr free current began mem point callee at_.into param refers passed p hp
    · obtain ⟨t, _, only, _⟩ := one u hu cu x hx
      exact ⟨t, only⟩
  have shown := fun v hv cov => B.calling.observations pr covered free soM frames reach (v := v) hv cov (taken v hv cov)
  have compared := source_compared pr free exA reachM
    (argsApart rowsPass covered codeFormed rootsTyped others rowsTake ways references R w permits src env start received
      pr free a (b :: since) soA)
    P.received distinct handed gives' (ClauseReads.ready_of_running P.first) arrives first point
  obtain ⟨_, boundary, of_f, _, _⟩ := P.boundary pr.static current mem point
  have countSource := fun v hv cov => count_sources (finish := a2.store) (result := bodyResult info h.act rs)
    (view := R.history src (ClauseReads.contractHistory g.act h.act a.trace atEnd.trace)) pr formed gives hv cov
    (params v hv cov) (initial v hv cov)
    (source_counted pr mem point callee boundary of_f at_.into at_.state)
    (fun e he => pr.ownership.counted free a P.first.1 ⟨.binding g.act e.name, []⟩ e.held
      ((Store.get?_root _ _).trans (P.ready.root (passedTo e he)))) rfl
  refine ⟨a2, { same, history := recorded, given := params, call := ?_, stored := stores,
                counts := fun cl tag hc use mem yes => (countSource u hu cu cl tag hc use mem yes).2
                kept := fun p old => by rw [ended]; exact keptAt p old, away
                reads := fun e he read => by rw [endAt, Machine.afterRow_store]; exact places e he read }⟩
  intro v hv cov available
  have checked : callCompared (R.setting src) (σ.applyAll before) info v a1.store (parameters g.act info args) = true := by
    unfold callCompared
    rw [InPlaceCalls.accesses_none declared, stores]
    exact compared
  obtain ⟨last, lookups⟩ := lastApart a2 restored v hv cov
  refine returned_of_replay (taken v hv cov) (auth v hv cov) last lookups
    (R.history src (ClauseReads.contractHistory g.act h.act a.trace atEnd.trace))
    (fun op hop => ?_) checked (one v hv cov)
    (shown_alike pr.laws cov (CallWriteApart.formed_roots formed) (shown v hv cov)) storeTyped
    (fun x ty z hz => (folds x ty z hz).1) ?_
  · rw [callee, pr.reads.rows.source fn mem] at hop
    cases hop
  intro cl tag hc use mem
  cases physical : info.capturedCount use with
  | true => exact (countSource v hv cov cl tag hc use mem physical).1
  | false =>
  refine Or.inl ⟨available cl tag hc use mem physical, ?_⟩
  refine selection (a := a1)
    (b := { a2 with history := R.history src (ClauseReads.contractHistory g.act h.act a.trace atEnd.trace) })
    (result := bodyResult info h.act rs) (value := packResults rs) rfl (initial v hv cov) ?_ hc mem physical
    (available cl tag hc use mem physical)
  intro e he read valid ty referent present r refs used t only target
  have place := places e he read
  have heads : WaysKept.HeadsKept a1.store a2.store e.held :=
    heads_after (empty := []) replayed (fun _ _ _ no => (List.not_mem_nil no).elim) (fun _ _ => by rw [stores]) kept
      place.roots place.heads
  obtain ⟨number, slots⟩ := words a2 restored v hv cov e he read valid ty referent present r refs used t only target
  cases entries : t.entriesLength with
  | true => exact number entries
  | false =>
  refine heads.target_from (fun p hp _ => present p hp) ?_ entries target
  intro p x y el tp path suffix origin _ _ here there along walked
  obtain ⟨i, original⟩ := place.original
  rw [← endAt] at original
  have unconsumed : WaysKept.Unconsumed atEnd.trace i (.binding g.act (entryName e.name)) e.held := by
    obtain ⟨_, bound, selection⟩ := original
    exact WaysKept.unconsumed_of_selection selection bound
  exact WaysKept.slots_of_unconsumed pr.laws unconsumed heads here there along
    (slots p x y el tp path suffix origin here there along walked i original)

#print axioms transfer_kept

end Kernel.DescribeProof.Returns
