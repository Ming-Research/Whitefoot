module

public import Whitefoot.DescribeProof.Returns.Restore
public import Whitefoot.DescribeProof.WaysKept.HostTargets
public import Whitefoot.OwnProofs.OtherRoots
public import Whitefoot.DescribeProof.HostInputs
public import Whitefoot.DescribeProof.HostOutcome
public import Whitefoot.DescribeProof.BodyDelivery
public import Whitefoot.DescribeProof.HostResult

/-!
# From the host's answer to the caller's next arrival (#2192)

The result is the value of the production or immediate response. Its
clauses are transferred to the arrival before the destination write.
For a host function there is no operation-table evaluation of a second
set of windows. The acts that receive the result and the walk from that
point use the same interface as a body return.
-/

@[expose] public section


namespace Kernel.DescribeProof.HostCalls

open FormsProof Arrivals _root_.Kernel.DescribeProof.Formed

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env}
  {start : EntryStart} {received : start.Formed} {m : Machine SourcePt} {prior : List (Machine SourcePt)}

/-- The selected edge and the returning host row use the declaration
of the same target at the same token. Phase five only joins a start. -/
theorem host_declaration (h : DescribePremises w permits src env start received)
    {s : StrandId} {act : ActId} {made : Machine SourcePt} {earlier : List (Machine SourcePt)}
    {g : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
    {host : HostFn} {owned : List Owned} {waits : Bool} {dest : Place} {writes : List Place} {next : SourcePt}
    (row : CallRow R src prior s act made earlier g strand store events (.host host owned waits dest writes next))
    {fn : SourceFn} {stmt : Tree} {e : SymEdge (R.setting src)} {c : SymCall (R.setting src)}
    (land : CallLanding.Delivered (R.params src) (R.stateParams src) (R.source src) fn g.point stmt g.act
      [dest] (.host host owned waits dest writes next) next e c)
    {st : State (R.setting src)} {inputs args : SValuation → Prop} {a1 : ArrivalAt (R.setting src)}
    (here : Here R src made earlier s g strand fn stmt st inputs)
    (at_ : ArgumentsAt R src made earlier s g e.callPoint e.acts c.info (walkLeaves e c.after).2 st inputs a1 args) :
    (SPt.of g.point).phase ≠ 5 ∧
    ∃ offset t names sig ty written d,
      (R.params src).target g.point.fn offset = some t ∧ t.kind = .host host names false ∧
      t.waits = waits ∧ host = t.name ∧ c.info.callee = t.name ∧
      R.declaration src t.name = some (sig, ty, written) ∧ (R.stateParams src).declared t.name = some d ∧
      DeclarationAgrees R src t sig ty written d ∧
      c.info.contract = d.contract ∧ c.info.ctx = d.ctx ∧ c.info.resultTy = ty := by
  have five : (SPt.of g.point).phase ≠ 5 := by
    rw [SPt.of_plain here.caller]
    intro phase
    have ran := row.row
    rw [here.source_of_non_goto ran (fun _ eq => by cases eq)] at ran
    unfold sourceRowOf at ran
    obtain ⟨_, _, eq⟩ := InPlaceCalls.sourceRow_joins (pt := g.point) phase ran
    cases eq
  obtain ⟨offset, t, names, found, kind, name, waits_⟩ := land.1
  rw [← here.named] at found
  obtain ⟨sig, ty, written, d, declared, symbolic, agree⟩ := h.declarations _ _ _ found
  have given := (InPlaceCalls.continuation_given h.accepts h.reads at_.into five).1
  obtain ⟨other, lookup, contract, ctx, result⟩ := given.contract
  rw [← name] at lookup
  obtain rfl := Option.some.inj (lookup.symm.trans symbolic)
  exact ⟨five, offset, t, names, sig, ty, written, _, found, kind, waits_,
    (agree.host host names false kind).1, name.symm, declared, symbolic, agree, contract, ctx,
    result.trans agree.result.1⟩

/-- A host with no declared writes can still receive references. Keep
the caller's entire argument store, including any saved update target,
until the result write. The host's end supplies the new history. -/
theorem read_only_kept {ms earlier : List (Machine SourcePt)} {s : StrandId}
    {made atEnd : Machine SourcePt} {g : Frame SourcePt} {store : Store} {events : List RowEvent}
    {host : HostFn} {owned : List Owned} {waits : Bool} {dest : Place} {writes : List Place} {next : SourcePt}
    {st : State (R.setting src)} {info : CallInfo (R.setting src)} {a : ArrivalAt (R.setting src)}
    {args : SValuation → Prop} {params : List (RootEntry (R.setting src).toRelSetting)}
    (ended : CallEnds R src ms s made earlier g store events params atEnd (.host host owned waits dest writes next))
    {sig : EntrySig (R.setting src)} {ty : (R.setting src).Ty} {written : List (R.setting src).Ty}
    {t : CallTarget} {d : DeclaredFn (R.setting src)} {names : List String}
    (kind : t.kind = .host host names false) (agree : DeclarationAgrees R src t sig ty written d)
    (callee : info.callee = t.name)
    (noneWritten : (R.setting src).rowWrites info.callee = [])
    (plain : (∀ x, ¬ info.readsThrough x) ∨ (info.refs = [] ∧ ∀ e ∈ params, ∃ w, e.held = .owned w))
    (folds : StoresFold a) (typed : StoreTyped (R.setting src) st a)
    (given : ∀ v, args v → CoversUnder (R.setting src) st a v → ReturnArgs (R.setting src) st info v params)
    (checked : ∀ v, args v → CoversUnder (R.setting src) st a v →
      callCompared (R.setting src) st info v a.store params = true)
    (result : RootEntry (R.setting src).toRelSetting) :
    StoreKept R src ms s made earlier g store events (.host host owned waits dest writes next)
      st info a args { a with history := R.history src atEnd.trace } params result atEnd := by
  have noRow : (R.setting src).rowOp info.callee = none := by
    rw [callee, agree.hostNoRow host names false kind]
  have empty : callWrites (R.setting src) info st.canon = [] := by simp [callWrites, noneWritten]
  refine ⟨⟨rfl, rfl, rfl, fun _ _ _ _ => rfl⟩, given, ?_, ended, rfl, ?_, ?_⟩
  · intro v hv cov available
    have compared := checked v hv cov
    refine InPlaceCalls.returned_unchanged typed folds empty compared
      (by simp only [rowExecuted, noRow, Option.all_none])
      (by simp only [rowAgrees, noRow, Option.all_none])
      ?_
    rcases plain with noReads | ⟨refs, _⟩
    · exact host_read_sources noReads available st v
    · intro cl tag mem u hu
      refine ⟨available cl tag mem u hu, fun _ _ r passed => ?_⟩
      rw [refs] at passed
      cases passed
  · intro e he reads p hp
    rcases plain with noReads | ⟨_, owned_⟩
    · exact (noReads e.name reads).elim
    · obtain ⟨w, held⟩ := owned_ e he
      rw [held] at hp
      cases hp
  · intro v _ _ q mem
    simp [callPlaces, empty] at mem

open StrandLocal

/-- Clearing an update destination and waiting for the host both preserve
the information needed for a put beside the hole. Only the latter step
requires the root to be readable. -/
theorem writable_before {a store before : Store} {dest p : Place} {Z : Root → Prop}
    (initial : BodyStoresAgree a store [dest])
    (away : store.get? dest = none → dest.overlaps p = false)
    (kept : SameOn Z store before) (read : Z p.root) : StorePut.Agrees a before p := by
  let holes := [dest].filter (fun d => (store.get? d).isNone)
  have cleared : SameOn Z store (a.emptied holes) :=
    Returns.emptied_same (fun d hd => Option.isNone_iff_eq_none.mp (List.mem_filter.mp hd).2)
      (fun q _ off => initial.2.2 q fun d hd gone =>
        Bool.eq_false_iff.mp (off d (List.mem_filter.mpr ⟨hd, by rw [gone]; rfl⟩)))
      (fun x _ _ => by rw [initial.2.1])
  have first := Returns.beside p holes a (by
    intro d hd
    obtain ⟨mem, empty⟩ := List.mem_filter.mp hd
    obtain rfl := List.mem_singleton.mp mem
    exact away (Option.isNone_iff_eq_none.mp empty))
  have same : SameOn Z before (a.emptied holes) :=
    ⟨fun r hr => (cleared.root r hr).trans (kept.root r hr).symm,
      fun x n hn => (cleared.act x n hn).trans (kept.act x n hn).symm⟩
  refine first.compose ⟨⟨same.placeExists p.path read, ?_⟩, ?_⟩
  · intro q below
    exact get?_same same (q := q) (by rw [(ov_covers_iff.mp below).1]; exact read)
  · unfold Store.selectsEntry
    rw [same.get? p.path.dropLast read]

/-- The saved result and each written parameter are readable by the
caller, including when the host suspends its strand. -/
theorem delivery_readable (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    {s : StrandId} {act : ActId} {made : Machine SourcePt} {earlier : List (Machine SourcePt)}
    {g : Frame SourcePt} {strand : Strand SourcePt} {store : Store}
    {events : List RowEvent} {fn : HostFn} {args : List Owned} {waits : Bool}
    {dest : Place} {writes : List Place} {next : SourcePt}
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) made)
    (row : CallRow R src prior s act made earlier g strand store events (.host fn args waits dest writes next)) :
    ∀ p ∈ dest :: writes, Readable id s strand.holding p.root := by
  obtain ⟨live, x, found, _, idle, mode, rest, stack⟩ := id row.ready
  have equal : x = strand := Option.some.inj (found.symm.trans row.running)
  subst x
  have real := (h.runsAt free reach).source
  have run : RunningFrame (R.started src start received) env made s strand g :=
    ⟨reach, live, row.running, idle, mode, rest, stack⟩
  have ids := ExitHistory.frame_ids real live (List.mem_of_find?_eq_some row.running) g
    (by rw [stack]; exact List.mem_cons_self)
  intro p listed
  have read := OtherRoots.readable_of
    (StackOrder.hostPlaces real (Realized.run_running.mpr run) row.row p listed)
    (StateHeld.host_held atomicStackHolds real (Realized.run_running.mpr run) stack row.row p listed) ids
  rw [ExitOthers.strand_id row.running] at read
  exact read

/-- Every destination in the row, even one beyond a short answer, still
holds the argument arrival's value when the host starts writing. -/
theorem before_writes (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    {s : StrandId} {act : ActId} {made : Machine SourcePt} {earlier : List (Machine SourcePt)}
    {g : Frame SourcePt} {strand : Strand SourcePt} {store initial before : Store}
    {events : List RowEvent} {fn : HostFn} {args : List Owned} {waits : Bool}
    {dest : Place} {writes : List Place} {next : SourcePt}
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) made)
    (row : CallRow R src prior s act made earlier g strand store events (.host fn args waits dest writes next))
    (initially : ArgumentStoresAgree initial store events (.host fn args waits dest writes next))
    (kept : SameOn (Readable id s strand.holding) store before) :
    writes.Pairwise (fun p q => p.overlaps q = false) ∧
    ∀ p ∈ writes, StorePut.Agrees initial before p ∧
      initial.get? p = before.get? p ∧ ∃ v, initial.get? p = some (.owned v) := by
  obtain ⟨live, x, found, _, idle, mode, rest, stack⟩ := id row.ready
  have equal : x = strand := Option.some.inj (found.symm.trans row.running)
  subst x
  have real := (h.runsAt free reach).source
  have run : RunningFrame (R.started src start received) env made s strand g :=
    ⟨reach, live, row.running, idle, mode, rest, stack⟩
  refine ⟨writes_apart real (Realized.run_running.mpr run) row.row, ?_⟩
  intro p mem
  have listed : p ∈ dest :: writes := List.mem_cons_of_mem _ mem
  have read := delivery_readable h free reach row p listed
  have away := WaysKept.host_off_hole h free reach row mem
  have same := BodyStoresAgree.single_read (dest := dest) initially p away
  obtain ⟨v, value⟩ := WaysKept.host_filled h free reach row mem
  exact ⟨writable_before (dest := dest) initially away kept read,
    same.trans (get?_same kept (q := p) read).symm, v, same.trans value⟩

open SerialMemberCalls (Puts)

/-- Use the store and the prefix from either branch of host_ended.
Only the prefix is replayed, so intervening writes to unrelated roots
never enter the symbolic arrival. -/
theorem replay_writes (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    {s : StrandId} {act : ActId} {made : Machine SourcePt} {earlier : List (Machine SourcePt)}
    {g : Frame SourcePt} {strand : Strand SourcePt} {store initial before : Store}
    {events : List RowEvent} {fn : HostFn} {args : List Owned} {waits : Bool}
    {dest : Place} {writes : List Place} {next : SourcePt}
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) made)
    (row : CallRow R src prior s act made earlier g strand store events (.host fn args waits dest writes next))
    (initially : ArgumentStoresAgree initial store events (.host fn args waits dest writes next))
    {values : List Held} {finish : Store}
    (kept : SameOn (Readable id s strand.holding) store before)
    (actual : Puts before (writes.zip values) finish) :
    let result := hostWritten initial (writes.zip values)
    Puts initial (writes.zip values) result ∧
    (∀ p ∈ writes, result.get? p = finish.get? p) ∧
    (∀ p ∈ writes.drop values.length, result.get? p = initial.get? p) ∧
    (∀ q, (∀ p ∈ writes, p.overlaps q = false) → result.get? q = initial.get? q) := by
  obtain ⟨apart, same⟩ := before_writes h free reach row initially kept
  have replay := replay_prefix writes values (a := initial) actual (fun p hp => (same p hp).1)
  exact ⟨replay, puts_agree writes values replay actual apart (fun p hp => (same p hp).2.1),
    (puts_readback writes values replay apart).2, fun _ => puts_apart writes values replay⟩

theorem host_goes_on (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    (known : CodeKnown R src) (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (reads : ReadsThere R src m prior)
    {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    {made atEnd : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt}
    {strand : Strand SourcePt} {store : Store} {events : List RowEvent} {host : HostFn}
    {owned : List Owned} {waits : Bool} {dest : Place} {writes : List Place} {next : SourcePt}
    (row : CallRow R src prior s f.readAct made earlier g strand store events
      (.host host owned waits dest writes next))
    (closed : (R.symbolic src).opens (PointReading.statement g.point) = [])
    (moment : R.Moment src m prior s f m.view [])
    {fn : SourceFn} (hf : fn ∈ (R.source src).fns) {e : SymEdge (R.setting src)}
    (live : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) fn)
    (source : e.src = g.point) (dst : e.dst = f.point)
    {c : SymCall (R.setting src)} (called : e.call = some c)
    {st : State (R.setting src)} {inputs args : SValuation → Prop} {a1 a2 : ArrivalAt (R.setting src)}
    (at_ : ArgumentsAt R src made earlier s g e.callPoint e.acts c.info (walkLeaves e c.after).2 st inputs a1 args)
    (acts : ArgumentActs e.acts)
    (initial : VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of g.point)
      (R.reading src made earlier s g) inputs)
    (argued : ArgumentsGiven R src made s g st e.acts c.info (R.reading src made earlier s g) inputs store events
      (.host host owned waits dest writes next) a1 args)
    {params : List (RootEntry (R.setting src).toRelSetting)}
    {sig : EntrySig (R.setting src)} {ty : (R.setting src).Ty} {written : List (R.setting src).Ty}
    {t : CallTarget} {d : DeclaredFn (R.setting src)} {names : List String}
    (kind : t.kind = .host host names false)
    (agree : DeclarationAgrees R src t sig ty written d)
    (ordinary : t.closes = false) (supplied : d.ctx.supplied = true)
    (contract : c.info.contract = d.contract) (ctx : c.info.ctx = d.ctx) (type : c.info.resultTy = ty)
    (callee : c.info.callee = t.name)
    (fixed : ∀ x, dest.root ≠ .constant x)
    {value : Held} {values : List Held}
    (wrote : HostWrote (m :: prior) s made earlier g strand store events host owned waits dest writes next
      value values atEnd)
    (meets : ResultMeets (R.setting src) sig ty params (.binding g.act sig.contract.result) store
      (hostWritten store ((writes.map strand.reached).zip values)) (R.history src made.trace) value) :
    let result : RootEntry (R.setting src).toRelSetting :=
      { name := sig.contract.result, root := .binding g.act sig.contract.result, held := value, ty }

    StoreKept R src (m :: prior) s made earlier g store events
      (.host host owned waits dest writes next) (st.applyAll e.acts)
      c.info a1 args a2 params result atEnd →
    (ResultGiven R src c.info a1 a2 params result →
      ReceivesDelivery R src m prior s f e c st a1 args a2 result) →
    GoesOn R src m prior s f e.callPoint (st.applyAll e.acts) c.info (walkLeaves e c.after).2 a1 args a2 params result := by
  intro result kept takes
  have post : ResultGiven R src c.info a1 a2 params result :=
    delivered_result argued fixed wrote kept.same kind meets agree ordinary supplied contract ctx type
  refine ⟨post, delivered_way h covered formed free known parts so reads ready arrives row closed moment
    hf live source dst called at_ acts initial argued kept post ?_ (takes post)⟩
  intro v _ _ op rowOp
  rw [callee, agree.hostNoRow host names false kind] at rowOp
  cases rowOp

/-- For a target taking values only, the row and the checked declaration
suffice to recover the caller's store and result. The concrete delivery
supplies the store at the destination write, including any waiting steps.
The statement need only take the result. The shared edge proof then
carries the caller's versions through the continuation. -/
theorem owned_delivery (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src start received) env)
    (accepted : AcceptedCodeFormed) (known : CodeKnown R src)
    (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (reads : ReadsThere R src m prior)
    {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {fn : HostFn} {args : List Owned} {waits : Bool} {dest : Place}
    {writes : List Place} {next : SourcePt}
    (row : CallRow R src prior s f.readAct made earlier g strand store events
      (.host fn args waits dest writes next))
    (same : next.caller = g.point.caller)
    {t : CallTarget} {sig : EntrySig (R.setting src)} {ty : (R.setting src).Ty}
    {written : List (R.setting src).Ty} {d : DeclaredFn (R.setting src)}
    (declared : R.declaration src t.name = some (sig, ty, written))
    (ordinary : t.closes = false) (supplied : d.ctx.supplied = true)
    (owned : ¬ ∃ p ∈ t.params, p.2 ≠ .owned)
    (closed : (R.symbolic src).opens (PointReading.statement g.point) = [])
    {caller : SourceFn} (hf : caller ∈ (R.source src).fns) {e : SymEdge (R.setting src)}
    (live : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) caller)
    (source : e.src = g.point) (dst : e.dst = next)
    {c : SymCall (R.setting src)} (called : e.call = some c)
    (acts : ArgumentActs e.acts)
    {st : State (R.setting src)} {inputs values : SValuation → Prop} {a1 : ArrivalAt (R.setting src)}
    (initialVersions : VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of g.point)
      (R.reading src made earlier s g) inputs)
    (at_ : ArgumentsAt R src made earlier s g e.callPoint e.acts c.info (walkLeaves e c.after).2 st inputs a1 values)
    (given : ArgumentsGiven R src made s g st e.acts c.info (R.reading src made earlier s g) inputs store events
      (.host fn args waits dest writes next) a1 values)
    (five : (SPt.of g.point).phase ≠ 5)
    (agree : DeclarationAgrees R src t sig ty written d) (formed : sig.formed = true)
    {r : StrandReach} {act : ActId} {scope : List (String × String)} {fuel : Nat}
    {trees : List Tree} {mk : SourcePt → List Passed → SourcePt} {u : Store} {acc : List RowEvent}
    {saved : Place} {resume : Option SourcePt} {nm : String → String} {result site : String}
    {value : String → Tree → Option (List (Act (R.setting src)) × String)}
    (ran : execRow r (targetRow mk (R.params src) (R.source src) act scope fuel t trees saved resume) u acc =
      .ok store events (.host fn args waits dest writes next))
    (built : callInfoBy value
      { callee := t.name, decl := d, args := (t.params.map (·.1)).zip trees, way := .target t }
      nm result site = some (e.acts, c.info)) :
    let answer := env.inputs.hostOutcome g.origin (made.counts g.origin).hostCalls
    let entry : RootEntry (R.setting src).toRelSetting :=
      { name := sig.contract.result, root := .binding g.act sig.contract.result, held := answer, ty }
    (∀ a2 params atEnd last,
      f = { g with point := next } → dest = saved →
      StoreKept R src (m :: prior) s made earlier g store events (.host fn args waits dest writes next)
        (st.applyAll e.acts) c.info a1 values a2 params entry atEnd →
      ResultGiven R src c.info a1 a2 params entry →
      HostGives R src made g strand store fn args writes params answer
        (env.inputs.hostWrites g.origin (made.counts g.origin).hostCalls) →
      HostWrote (m :: prior) s made earlier g strand store events fn args waits dest writes next answer
        (env.inputs.hostWrites g.origin (made.counts g.origin).hostCalls) atEnd →
      Arrivals.JoinWrite (Readable id s strand.holding) atEnd.trace m.trace dest →
      SameOn (Readable id s strand.holding) store last → last.put dest (some answer) = some m.store →
      ReceivesDelivery R src m prior s f e c st a1 values a2 entry) →
    ∃ a2 params atEnd,
      StoreKept R src (m :: prior) s made earlier g store events (.host fn args waits dest writes next)
        (st.applyAll e.acts) c.info a1 values a2 params entry atEnd ∧
      GoesOn R src m prior s f e.callPoint (st.applyAll e.acts) c.info (walkLeaves e c.after).2 a1 values a2 params entry := by
  intro answer entry takes
  obtain ⟨saved_, _, _, name, ⟨names, kind⟩, callee, contract, ctx, type, folds, typed,
      params, targets, passed, _, _, plain, compare, returned⟩ :=
    host_inputs h covered at_ given five agree formed ran built (fun refs => (owned refs).elim)
  have noWrites : (R.setting src).rowWrites t.name = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro w mem
    have listed := agree.rows w mem
    unfold CallTarget.referenceParams referencesOf at listed
    obtain ⟨p, hp, _⟩ := List.mem_map.mp listed
    obtain ⟨there, mode⟩ := List.mem_filter.mp hp
    exact owned ⟨p, there, by simpa using mode⟩
  obtain ⟨frame, moment, fit, meets, fixed, atEnd, first, last, wrote, ended, initial, puts, _, _, final, delivery, put⟩ :=
    host_ended (ty := ty) (written := written) h free so.execution ready arrives row same (by rw [name]; exact declared) passed
  have kept := read_only_kept ended kind agree callee (by rw [callee, noWrites]) (.inr (plain owned))
    folds typed returned (fun v _ _ => compare (fun refs => (owned refs).elim) v) entry
  have empty : writes = [] := by
    rw [passed.2.2.2.2.symm]
    have found := passed.2.2.2.1
    rw [agree.name, noWrites] at found
    change some [] = some targets at found
    rw [← Option.some.inj found, List.map_nil]
  rw [empty, List.zip_nil_left] at puts
  have unchanged : first = atEnd.store := Eq.symm puts
  rw [unchanged] at initial
  have point : e.dst = f.point := by rw [frame]; exact dst
  refine ⟨_, params, atEnd, kept, ?_⟩
  exact host_goes_on h covered accepted free known parts so reads ready arrives row closed moment
    hf live source point called at_ acts initialVersions given kind agree ordinary supplied contract ctx type
    callee fixed wrote meets kept fun post =>
      takes _ params atEnd last frame saved_ kept post
        ⟨sig, ty, written, targets, by rw [name]; exact declared, passed, fit, meets⟩
        wrote delivery (initial.trans final) put

end Kernel.DescribeProof.HostCalls
