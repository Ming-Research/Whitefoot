import Whitefoot.DescribeProof.CallWriteApart
import Whitefoot.DescribeProof.HostDelivery
import Whitefoot.DescribeProof.HostTargets
import Whitefoot.DescribeProof.Returns.ObservationResult
import Whitefoot.DescribeProof.Returns.Ancestors

/-!
# The arrival after the host writes its parameters

The host may stop partway through the target list. Replay just the
actual writes, but compare every target with the machine at delivery.
-/

namespace Kernel.DescribeProof.HostCalls

open CallProof StrandLocal
open SerialMemberCalls (Puts)

variable {ws : List (String × Place)}

private theorem prefix_edits : ∀ (ps : List Place) (vs : List Held) {a b : Store},
    Puts a (ps.zip vs) b → (∀ p ∈ ps, Returns.Listed ws p) →
    KeptOutside (fun _ => True) (Returns.Listed ws) a b
  | [], _, _, _, puts, _ => by
    obtain rfl := puts
    exact fun _ _ => .refl
  | _ :: _, [], _, _, puts, _ => by
    obtain rfl := puts
    exact fun _ _ => .refl
  | p :: ps, _ :: vs, _, _, ⟨_, _, put, rest⟩, listed => by
    intro r _
    refine FrameStep.Edits.trans (FrameStep.Edits.of_put put ?_ r)
      (prefix_edits ps vs rest (fun q hq => listed q (List.mem_cons_of_mem _ hq)) r trivial)
    exact ⟨p, listed p List.mem_cons_self, ov_covers_refl p⟩

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env}
  {start : EntryStart} {received : start.Formed} {prior earlier : List (Machine SourcePt)}
  {s : StrandId} {act : ActId} {made atEnd : Machine SourcePt} {g : Frame SourcePt}
  {strand : Strand SourcePt} {store before : Store} {events : List RowEvent}
  {fn : HostFn} {args : List Owned} {waits : Bool} {dest : Place} {writes : List Place} {next : SourcePt}

private theorem targets_mutable (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) made)
    (row : CallRow R src prior s act made earlier g strand store events (.host fn args waits dest writes next)) :
    ∀ p ∈ writes, ∀ c, p.root ≠ .constant c := by
  obtain ⟨owned, run⟩ := (h.runsAt free reach).owned
  obtain ⟨going, x, found, _, idle, mode, rest, stack⟩ := id row.ready
  have equal : x = strand := Option.some.inj (found.symm.trans row.running)
  subst x
  refine HostPlaces.with_call (dest := dest) (writes := writes) (name := fn) (args := args)
    (waits := waits) (n := next) (evs := events) (store := store)
    (Q := fun _ _ _ _ _ => ∀ p ∈ writes, ∀ c, p.root ≠ .constant c)
    ?_ owned run ⟨⟨owned.2.2.1, rfl, Realized.run_calm⟩, going, found, idle, mode, rest, stack⟩ stack row.row
  intro d frames call p mem
  have all := d.history.agree.2 d.running.2.1 _ _ d.running.2.2.1
  rw [Strand.awaited_run d.running.2.2.2.2.1, d.running.2.2.2.1, frames] at all
  exact HostSites.fixed frames (by rw [frames]; exact all.2) (call.source (List.mem_cons_of_mem _ mem))

/-- This precedes the use of the post-call half of call separation. -/
theorem taken_after_writes (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) made)
    (row : CallRow R src prior s act made earlier g strand store events (.host fn args waits dest writes next))
    {a1 : ArrivalAt (R.setting src)} {params : List (RootEntry (R.setting src).toRelSetting)}
    (initially : ArgumentStoresAgree a1.store store events (.host fn args waits dest writes next))
    {m : Machine SourcePt} (ended : CallEnds R src (m :: prior) s made earlier g store events params atEnd (.host fn args waits dest writes next))
    (ordered : ws.map Prod.snd = writes)
    {values : List Held} (kept : SameOn (Readable id s strand.holding) store before)
    (actual : Puts before (writes.zip values) atEnd.store) :
    let a2 := { a1 with store := hostWritten a1.store (writes.zip values), history := R.history src atEnd.trace }
    TakenAfter R src (m :: prior) s made earlier g store events (.host fn args waits dest writes next)
      ws a1 a2 params atEnd := by
  obtain ⟨apart, filled⟩ := before_writes h free reach row initially kept
  obtain ⟨puts, readback, _, outside⟩ := replay_writes h free reach row initially kept actual
  have listed : ∀ p ∈ writes, Returns.Listed ws p := by
    rw [← ordered]
    intro p hp
    obtain ⟨⟨x, q⟩, hq, eq⟩ := List.mem_map.mp hp
    exact ⟨x, by change q = p at eq; subst q; exact hq⟩
  have member : ∀ z ∈ ws, z.2 ∈ writes := by
    rw [← ordered]
    exact fun _ hz => List.mem_map_of_mem hz
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ended, ?_, ?_, fun z hz => readback _ (member z hz)⟩
  · intro x ty k _
    exact (outside ⟨.constant x, []⟩ fun p hp =>
      ov_overlaps_of_root (targets_mutable h free reach row p hp x)).symm
  · intro p away
    apply outside
    intro q hq
    obtain ⟨x, hx⟩ := listed q hq
    exact Bool.eq_false_iff.mpr (away (x, q) hx)
  · refine Returns.ancestors (prefix_edits writes values puts listed)
      (separate_targets (by rw [ordered]; exact apart)) ?_
    intro z hz i hi
    obtain ⟨v, value⟩ := (filled _ (member z hz)).2.2
    exact Returns.above_present (p := z.2) (s := a1.store) (a := v) (by simp [ownedAt, value]) i hi

open StateProof.CallWrites (chosenTargets)
open StateProof

/-- The residual selection obligation for a host write through a projected
reference or a range. Direct roots are handled by resolve_whole. -/
def HostPartsResolved (state : State (R.setting src)) (info : CallInfo (R.setting src))
    (sig : EntrySig (R.setting src)) (a1 : ArrivalAt (R.setting src)) (out : SValuation → Prop)
    (params : List (RootEntry (R.setting src).toRelSetting)) : Prop :=
  ∀ v, out v → CoversUnder (R.setting src) state a1 v →
      ∀ x ∈ callWrites (R.setting src) info state.canon, x.2 = { path := [] } →
      ∀ e ∈ params, ∀ region, (e.name, region) ∈ (R.setting src).rowWrites info.callee →
        info.actualWrite state.canon (e.name, region) = some x →
        ∀ r, info.refs.lookup e.name = some r → x.1 = state.canon r →
        state.tyOf x.1 = some e.ty → contentIn (evalAll (R.setting src) v state) x.1 = some e.held →
        ∀ t ty p actual, (R.setting src).referent e.ty = some ty →
        chosenTargets state v x = [t] → targetAt (R.setting src) state v a1.store t e.held ty = true →
        contentIn (evalAll (R.setting src) v state) (state.rangeSource t.root x.1).ref = some e.held →
        (state.tyOf (state.rangeSource t.root x.1).ref).bind (R.setting src).referent = some ty →
        captureTyped (R.setting src) ty (sig.ranges.lookup e.name) a1.store p e.held = true →
        captureContents a1.store e.held = some actual →
        ¬ DirectRoot state x.1 t e.held → Returns.ResolveParts state v a1.store x t e.held ty actual

/-- Replay before deriving separation, lookup preservation and formal
observations. The latter use the caller's trace and the same replayed
writes as the type proof, with no callee frame. -/
theorem written_kept (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src start received) env)
    (reachRows : ParametersReachAtRows) (led : EveryDescribed CallLed)
    (selects : EveryDescribed SelectsReferences)
    {m : Machine SourcePt} {f : Frame SourcePt}
    (so : DescribedSoFar (R := R) src env start received m prior)
    (apart : CallWriteApart R src env start m prior)
    (ready : Ready m s f) (arrived : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events (.host fn args waits dest writes next))
    {q : SPt} {pre post : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)} {inputs out : SValuation → Prop} {a1 : ArrivalAt (R.setting src)}
    (at_ : ArgumentsAt R src made earlier s g q pre info post st inputs a1 out)
    (five : (SPt.of g.point).phase ≠ 5)
    (arguments : ArgumentsGiven R src made s g st pre info (R.reading src made earlier s g) inputs store events
      (.host fn args waits dest writes next) a1 out)
    {params : List (RootEntry (R.setting src).toRelSetting)}
    (ended : CallEnds R src (m :: prior) s made earlier g store events params atEnd (.host fn args waits dest writes next))
    {values : List Held} (kept : SameOn (Readable id s strand.holding) store before)
    (actual : Puts before (writes.zip values) atEnd.store)
    {sig : EntrySig (R.setting src)} {ty : (R.setting src).Ty} {written : List (R.setting src).Ty}
    {t : CallTarget} {d : DeclaredFn (R.setting src)} {names : List String}
    (kind : t.kind = .host fn names false) (agree : DeclarationAgrees R src t sig ty written d)
    (callee : info.callee = t.name) (contract : info.contract = d.contract)
    (ctx : info.ctx = d.ctx)
    {targets : List (Place × (R.setting src).Ty)}
    (passed : HostPassed (R.setting src) sig args writes params targets)
    (fit : hostWritesFit (R.setting src) targets values = true)
    (captures : EntryArguments.Captures sig a1.store params)
    (places : writes = ((R.setting src).rowWrites info.callee).flatMap fun p => selectedBy params p.1)
    (given : ∀ v, out v → CoversUnder (R.setting src) (st.applyAll pre) a1 v →
      ReturnArgs (R.setting src) (st.applyAll pre) info v params)
    (checked : ∀ v, callCompared (R.setting src) (st.applyAll pre) info v a1.store params = true)
    (result : RootEntry (R.setting src).toRelSetting) :
    let state := st.applyAll pre
    let a2 := { a1 with store := hostWritten a1.store (writes.zip values), history := R.history src atEnd.trace }
    HostPartsResolved (R := R) (src := src) state info sig a1 out params →
    StoreKept R src (m :: prior) s made earlier g store events (.host fn args waits dest writes next)
      state info a1 out a2 params result atEnd := by
  intro state a2 resolve
  obtain ⟨formed, transfer⟩ := CallWriteApart.call_formed h.accepts h.reads at_.into at_.state
  obtain ⟨well, folds, u, hu, cu⟩ := transfer_covers covered R src h.accepts h.reads h.laws h.sound
    (post := []) (by rw [List.append_nil]; exact transfer) at_.state (traced_run at_.traced) at_.taken
  obtain ⟨_, ordinary, _, bare, plain⟩ := agree.host fn names false kind
  have same : info.contract = sig.contract := by
    rw [contract, agree.contract, ordinary]
    simp [Contract.promising]
  have noReads := host_no_reads (info := info) (by rw [ctx]; exact agree.supplied) same plain
  have reach := newest_reached (soFar_before so row.before).execution
  have initially := arguments.2.2.2.2.1
  have whole : ∀ w ∈ (R.setting src).rowWrites info.callee, w.2 = { path := [] } := by
    rw [callee]
    exact bare
  have one : ∀ v, out v → CoversUnder (R.setting src) state a1 v →
      ∀ x ∈ callWrites (R.setting src) info state.canon, ∃ target ps, chosenTargets state v x = [target] ∧
        rowPlaces (R.setting src) state v a1.store x.1 target x.2 = some ps := by
    intro v hv cov x hx
    obtain ⟨e, he, region, listed, act, r, ref, canon, typed, value,
        target, ty, p, refers, only, selected, content, type, cap, _⟩ :=
      target_at_host h free covered led selects so row at_ five well hv cov passed
        (given v hv cov) captures arguments hx
    refine ⟨target, _, only, resolve_whole h.laws formed whole hx cov only selected content type cap ?_⟩
    intro a here bareRow
    exact resolve v hv cov x hx bareRow e he region listed act r ref canon typed value
      target ty p a refers only selected content type cap here
  have order : ∀ v, out v → CoversUnder (R.setting src) state a1 v →
      (callPlaces (R.setting src) state info v a1.store).map Prod.snd = writes :=
    fun v hv cov => (ordered_places well formed (given v hv cov) whole (one v hv cov)).trans places.symm
  have taken : ∀ v, out v → CoversUnder (R.setting src) state a1 v →
      TakenAfter R src (m :: prior) s made earlier g store events (.host fn args waits dest writes next)
        (callPlaces (R.setting src) state info v a1.store) a1 a2 params atEnd := by
    intro v hv cov
    exact taken_after_writes h free reach row initially ended (order v hv cov) kept actual
  refine ⟨(taken u hu cu).same, given, ?_, ended, rfl, fun e _ read => (noReads e.name read).elim,
    fun v hv cov => (taken v hv cov).taken⟩
  intro v hv cov available
  have here := taken v hv cov
  obtain ⟨last, lookups, _⟩ := (apart s f ready arrived made earlier g strand store events _ row q pre info post
    st inputs a1 out at_ v hv cov).2 a2 params atEnd here
  have puts := (replay_writes h free reach row initially kept actual).1
  have typed := typed_after_host h free covered reachRows led selects so row at_ five well hv cov passed
    (given v hv cov) captures arguments (a2 := a2) (callee.trans agree.name.symm) fit puts
    (order v hv cov) here last lookups
  let call : Returns.ObservationCall R src m prior :=
    ⟨s, f, made, earlier, g, strand, store, events, .host fn args waits dest writes next,
      q, pre, info, post, st, inputs, a1, out, row, at_⟩
  have observations := call.observations h covered free so reachRows hv cov here
  refine Returns.returned apart ready arrived row at_ hv cov ?_ here (checked v) (one v hv cov)
    (Returns.shown_alike h.laws cov (CallWriteApart.formed_roots formed) observations) typed
    (fun x ty z hz => (folds x ty z hz).1) ?_ available
  · intro op hop
    rw [callee, agree.hostNoRow fn names false kind] at hop
    cases hop
  · exact fun cl tag hc use mem => (host_read_sources noReads available state v cl tag hc use mem).2

end Kernel.DescribeProof.HostCalls
