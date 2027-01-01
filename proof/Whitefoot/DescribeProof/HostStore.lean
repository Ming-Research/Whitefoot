module

public import Whitefoot.DescribeProof.CallWriteApart
public import Whitefoot.DescribeProof.HostCuts
public import Whitefoot.DescribeProof.HostDelivery
public import Whitefoot.DescribeProof.HostTargets
public import Whitefoot.DescribeProof.ReferentVersions.Remaining
public import Whitefoot.DescribeProof.Returns.AfterReads
public import Whitefoot.DescribeProof.Returns.LiveNames
public import Whitefoot.DescribeProof.Returns.NamedWrites
public import Whitefoot.DescribeProof.Returns.WholeWrites
public import Whitefoot.DescribeProof.Returns.ObservationResult
public import Whitefoot.DescribeProof.Returns.Ancestors

/-!
# The arrival after the host writes its parameters

The host may stop partway through the target list. Replay just the
actual writes, but compare every target with the machine at delivery.
-/

@[expose] public section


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
  refine ⟨⟨⟨rfl, rfl, rfl, ?_⟩, ?_, ?_, fun z hz => readback _ (member z hz)⟩, ended⟩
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

open ReferentVersions

/-- Each nonempty capture witnesses a write in the caller's row.
For an empty range no element can supply that witness. -/
theorem tracked_of_places {rows : List RowEntry} {alive : String → Prop} {root : String}
    {d : FormalReads} {h arg : Held}
    (empty : heldPlaces arg = [] → Tracked rows alive root d)
    (cuts : ∀ q ∈ heldPlaces arg, ∃ path, BelowCut rows d h q path) :
    Tracked rows alive root d := by
  cases places : heldPlaces arg with
  | nil => exact empty places
  | cons q qs =>
    obtain ⟨_, e, mem, cat, param, _⟩ := cuts q (by rw [places]; exact List.mem_cons_self)
    exact tracked_row mem cat param

/-- Version evidence ends at the machine that starts the host row. -/
structure HostVersionInputs (w : Witness R) (src : SourceProgram) (made : Machine SourcePt)
    (earlier : List (Machine SourcePt)) (s : StrandId) (g : Frame SourcePt) : Prop where
  filled : EveryDescribed ThroughWritesFilled
  cuts : ∀ caller ∈ (R.source src).fns, ∀ body : Body R.BodyTy, FnRow R w src caller body →
    RunCuts R src s g.readAct caller.name body.row (knownOf R src caller) (UsedIn R src caller.name)
      (made :: earlier)

theorem host_version_inputs (covered : RunsCovered) (roots : SourceRootsTyped)
    (ways : EveryDescribed KeepsWays) (selects : ReferencesSelect) (refs : ReferentsTyped)
    (entries : LoopsPassTheirEntry) (headers : LoopHeadersUnderCuts) (calls : CallWritesUnderCuts)
    (ended : EndedStayEnded) (written : WrittenReferentsThere)
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    {m : Machine SourcePt} (so : DescribedSoFar (R := R) src env start received m prior)
    (row : CallRow R src prior s act made earlier g strand store events (.host fn args waits dest writes next)) :
    HostVersionInputs w src made earlier s g where
  filled := written covered acceptedCodeFormed roots ways selects refs
  cuts := run_cuts covered roots ways selects refs entries headers calls ended written h free
    (soFar_before so row.before) s g.readAct

/-- Facts at the caller's reading, before later moves clear temporary names. -/
def HostNameStart {σ : StateSetting} (st : State σ) (pre : List (Act σ))
    (a : ArrivalAt σ) (inputs : SValuation → Prop) : Prop :=
  ∃ made, HeldReferences.NumberList st made pre ∧
    ∀ u, inputs u → CoversUnder σ st a u →
      HeldReferences.NumberLasts st u a made ∧ SavedPlaces.SavedWith st u a made

/-- Only the selected formal roots use the caller's version cuts.
The ordinary plain case is handled directly in resolve_whole. -/
def HostWriteInputs (w : Witness R) (src : SourceProgram) (made : Machine SourcePt)
    (earlier : List (Machine SourcePt)) (s : StrandId) (g : Frame SourcePt)
    (st : State (R.setting src)) (pre : List (Act (R.setting src))) (inputs : SValuation → Prop)
    (info : CallInfo (R.setting src)) (a1 : ArrivalAt (R.setting src)) (out : SValuation → Prop)
    (params : List (RootEntry (R.setting src).toRelSetting)) : Prop :=
  let state := st.applyAll pre
  ∀ v, out v → CoversUnder (R.setting src) state a1 v →
    ∀ e ∈ params, ∀ region, (e.name, region) ∈ (R.setting src).rowWrites info.callee →
    ∀ x, info.actualWrite state.canon (e.name, region) = some x →
    ∀ t, chosenTargets state v x = [t] → ¬ PlainReference state x.1 t e.held →
    (heldPlaces e.held ≠ [] → HostNameStart st pre (R.reading src made earlier s g) inputs) ∧
    (∀ d, state.formal? t.root = some d → HostVersionInputs w src made earlier s g)

/-- The caller's names and version cuts at the argument valuation.
A whole write through a plain ordinary reference with no recorded
locations needs only its typed path. -/
def HostWriteSources (st : State (R.setting src)) (pre : List (Act (R.setting src)))
    (a : ArrivalAt (R.setting src)) (inputs : SValuation → Prop) (info : CallInfo (R.setting src))
    (a1 : ArrivalAt (R.setting src)) (out : SValuation → Prop)
    (params : List (RootEntry (R.setting src).toRelSetting)) : Prop :=
  let state := st.applyAll pre
  ∀ v, out v → CoversUnder (R.setting src) state a1 v →
    ∀ e ∈ params, ∀ region, (e.name, region) ∈ (R.setting src).rowWrites info.callee →
    ∀ x, info.actualWrite state.canon (e.name, region) = some x →
    ∀ r, info.refs.lookup e.name = some r → ∀ t, chosenTargets state v x = [t] →
    ¬ PlainReference state x.1 t e.held →
    (heldPlaces e.held ≠ [] → HostNameStart st pre a inputs) ∧
    ∀ d, state.formal? t.root = some d →
      ∃ rows alive, AtFormals state v (ValueAt (R.setting src) rows alive a1.store) ∧
        (heldPlaces e.held = [] → Tracked rows alive t.root d) ∧
        ∀ h, a1.capture d = some h → ∀ q ∈ heldPlaces e.held,
          (∃ path, CallWrites.pathOf state v t.root x.1 q = some path) → ∃ path, BelowCut rows d h q path

/-- Build the local resolution evidence at the very row that evaluated
the arguments. When the caller's cut need not cover the root, obtain
attribution independently of callPlaces, which discards unresolved writes. -/
theorem host_sources_of (h : DescribePremises w permits src env start received)
    (covered : RunsCovered) (free : RaceFreeRuns (R.started src start received) env)
    {m : Machine SourcePt} (so : DescribedSoFar (R := R) src env start received m prior)
    (row : CallRow R src prior s act made earlier g strand store events (.host fn args waits dest writes next))
    {q : SPt} {pre post : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)} {inputs out : SValuation → Prop} {a1 : ArrivalAt (R.setting src)}
    (at_ : ArgumentsAt R src made earlier s g q pre info post st inputs a1 out)
    (frames : FramesAgree) (reach : ParametersReachStorage)
    {params : List (RootEntry (R.setting src).toRelSetting)}
    (sources : HostWriteInputs w src made earlier s g st pre inputs info a1 out params)
    (returned : ∀ v, out v → CoversUnder (R.setting src) (st.applyAll pre) a1 v →
      ReturnArgs (R.setting src) (st.applyAll pre) info v params)
    (writers : let state := st.applyAll pre
      ∀ v, out v → CoversUnder (R.setting src) state a1 v →
      ∀ e ∈ params, ∀ region, (e.name, region) ∈ (R.setting src).rowWrites info.callee →
      ∀ x, info.actualWrite state.canon (e.name, region) = some x →
      ∀ t, chosenTargets state v x = [t] → ∀ d, state.formal? t.root = some d →
        ¬ RootWrite state t x.2 → ¬ FieldWrite state t x.2 → HostCallerCoverage w src made g d e.held ∨
          (∀ p ∈ heldPlaces e.held, attributedWrite state a1 t.root p = true)) :
    HostWriteSources (R := R) (src := src) st pre (R.reading src made earlier s g) inputs info a1 out params := by
  obtain ⟨formed, transfer⟩ := CallWriteApart.call_formed h.accepts h.reads at_.into at_.state
  have edge : OnEdge R src made earlier s g [] (st.applyAll pre) a1 out :=
    ⟨st, R.reading src made earlier s g, pre, [], inputs, by simpa using transfer, rfl,
      .point st inputs at_.state ⟨_, at_.traced, .inl rfl⟩, at_.taken⟩
  unfold HostWriteSources
  intro state v hv cov e he region listed x actual _ _ t only indirect
  obtain ⟨names, cutsAt⟩ := sources v hv cov e he region listed x actual t only indirect
  refine ⟨names, ?_⟩
  intro d formal
  have versions := cutsAt d formal
  have attr := writers v hv cov e he region listed x actual t only d formal
  have write : x ∈ callWrites (R.setting src) info (st.applyAll pre).canon :=
    List.mem_filterMap.mpr ⟨_, listed, actual⟩
  have chosen : t ∈ chosenTargets (st.applyAll pre) v x := by rw [only]; exact List.mem_cons_self
  obtain ⟨empty, field, whole⟩ := host_writer h covered free (soFar_before so row.before) row.ready at_ write
    (List.mem_filter.mp chosen).1 formal
  refine formal_source_at_host (ref := x.1) h covered free so row.before row.ready frames reach
    (versions.filled R w permits src env start received h free) versions.cuts edge
    (CallWriteApart.formed_roots formed) (unplaced_kept at_.taken ⟨v, hv⟩).2.1 hv cov formal (fun _ => empty) ?_
  by_cases forced : RootWrite state t x.2
  · exact Or.inl (whole forced)
  right
  by_cases fields : FieldWrite state t x.2
  · left
    refine ⟨t, rfl, ?_, field forced fields⟩
    have origin : Origin R src made earlier s g.readAct (SPt.of g.point) st
        (R.reading src made earlier s g) inputs :=
      .inr ⟨g, rfl, rfl, .point st inputs at_.state ⟨_, at_.traced, .inl rfl⟩⟩
    obtain ⟨caller, hg, name, _⟩ := origin_row h covered free (soFar_before so row.before) origin
    obtain ⟨r, lookup, eq⟩ := Returns.actual_ref (st := state) actual
    have operand := (run_call_operands h.static hg (traced_run at_.traced) name at_.into at_.state
      at_.taken v hv cov e.name r (mem_of_lookup _ lookup)).2
    have ret := returned v hv cov
    obtain ⟨other, member, nameEq, _, _, _, content⟩ := Returns.reference_entry formed ret lookup
    have unique := (List.nodup_cons.mp ret.2.1).2
    have byName := FormsProof.lookup_named unique member
    change other.name = e.name at nameEq
    rw [nameEq] at byName
    have same := Option.some.inj (byName.symm.trans (FormsProof.lookup_named unique he))
    subst other
    unfold chosenTargets at chosen
    rw [eq] at chosen
    exact operand.selected content (List.mem_filter.mp chosen).1 (List.mem_filter.mp chosen).2
  · exact Or.inr (attr forced fields)

/-- Resolve each whole host write at argument evaluation, independently
of the production of the answer or the resumption of the caller. -/
theorem resolved_host_writes (h : DescribePremises w permits src env start received)
    (covered : RunsCovered) (free : RaceFreeRuns (R.started src start received) env)
    (led : EveryDescribed CallLed)
    (selects : EveryDescribed SelectsReferences)
    {m : Machine SourcePt} {f : Frame SourcePt}
    (so : DescribedSoFar (R := R) src env start received m prior)
    (row : CallRow R src prior s f.readAct made earlier g strand store events (.host fn args waits dest writes next))
    {q : SPt} {pre post : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)} {inputs out : SValuation → Prop} {a1 : ArrivalAt (R.setting src)}
    (at_ : ArgumentsAt R src made earlier s g q pre info post st inputs a1 out)
    (five : (SPt.of g.point).phase ≠ 5)
    (arguments : ArgumentsGiven R src made s g st pre info (R.reading src made earlier s g) inputs store events
      (.host fn args waits dest writes next) a1 out)
    {params : List (RootEntry (R.setting src).toRelSetting)}
    {sig : EntrySig (R.setting src)}
    {targets : List (Place × (R.setting src).Ty)}
    (passed : HostPassed (R.setting src) sig args writes params targets)
    (captures : EntryArguments.Captures sig a1.store params)
    (given : ∀ v, out v → CoversUnder (R.setting src) (st.applyAll pre) a1 v →
      ReturnArgs (R.setting src) (st.applyAll pre) info v params)
    (well : (st.applyAll pre).WellFormed = true)
    (whole : ∀ w ∈ (R.setting src).rowWrites info.callee, w.2 = { path := [] })
    (resolve : HostWriteSources (R := R) (src := src) st pre (R.reading src made earlier s g) inputs
      info a1 out params) :
    let state := st.applyAll pre
    ∀ v, out v → CoversUnder (R.setting src) state a1 v →
      ∀ x ∈ callWrites (R.setting src) info state.canon, ∃ target ps, chosenTargets state v x = [target] ∧
        rowPlaces (R.setting src) state v a1.store x.1 target x.2 = some ps := by
  intro state
  have formed := (CallWriteApart.call_formed h.accepts h.reads at_.into at_.state).1
  intro v hv cov x hx
  obtain ⟨e, he, region, listed, act, r, ref, canon, typed, value,
      target, ty, p, refers, only, selected, content, type, cap, _, _, current⟩ :=
    target_at_host h free covered led selects so row at_ five well hv cov passed
      (given v hv cov) captures arguments hx
  refine ⟨target, _, only, resolve_whole h.laws formed whole hx cov only selected content type cap ?_⟩
  intro a here bareRow indirect
  obtain ⟨named, formalCuts⟩ := resolve v hv cov e he region listed x act r ref target only indirect
  have live := host_live h free covered so row at_ hv cov arguments e.name r e.held e.ty ty ref
    (by rw [← canon]; exact value) (by rw [← canon]; exact typed) refers
  have call := (InPlaceCalls.continuation_given h.accepts h.reads at_.into five).1
  have fromStart : HostNameStart st pre (R.reading src made earlier s g) inputs →
      SavedPlaces.NamedValue state v a1 (state.canon r) := by
    rintro ⟨madeNames, ok, startNames⟩
    have know := FormalsApart.runsKnown covered acceptedCodeFormed h.static
    have entry := HeldReferences.point_entry know _ _ at_.state
    exact SavedPlaces.live_argument h.laws entry ok call.evaluated.1 startNames at_.taken hv cov live
  have locations := fun nonempty => Returns.named_write (a := a1) h.laws well formed listed act ref
    typed refers value only (fromStart (named nonempty))
  have within : (state.writeSource (state.locationsOf target) target.root x.1).locs ≠ [] →
      heldWithin (R.setting src) state v target x.1 = true := by
    intro _
    by_cases empty : heldPlaces e.held = []
    · exact within_empty (Returns.written_ordinary formed hx only) selected content empty
    exact (locations empty).2
  have locs : ∀ q ∈ heldPlaces e.held,
      (state.writeSource (state.locationsOf target) target.root x.1).locs ≠ [] := by
    intro q mem empty
    obtain ⟨d, hd, sameRoot, _⟩ := (locations (List.ne_nil_of_mem mem)).1 q mem
    have canonX := Growing.canon_of_has well (has_of_tyOf typed)
    have member : d ∈ (state.writeSource (state.locationsOf target) target.root x.1).locs := by
      simp only [State.writeSource, List.mem_filter]
      rw [show state.canon x.1 = x.1 from canonX]
      exact ⟨hd, beq_iff_eq.mpr sameRoot⟩
    rw [empty] at member
    cases member
  cases formal : state.formal? target.root with
  | none =>
    refine Returns.whole_ordinary h.laws cov bareRow formal selected content cap here ?_ within
    exact fun _ => locs
  | some d =>
    obtain ⟨rows, alive, atFormals, tracked, cuts⟩ := formalCuts d formal
    obtain ⟨ver, rootTy, held, root, entryTy, capture, version⟩ := atFormals target.root d formal
    obtain ⟨base, place, agreement⟩ := cov.2.2.2.1 (target.root, ver) (mem_of_lookup _ root)
    dsimp only at agreement
    unfold RootAgreement at agreement
    rw [formal] at agreement
    obtain ⟨h0, ty0, parts⟩ := Iterations.formalParts_of h.laws agreement
    have sameCapture : h0 = held := Option.some.inj (parts.capture.symm.trans capture)
    have sameType : ty0 = rootTy := Option.some.inj (parts.entryTy.symm.trans entryTy)
    subst h0
    subst ty0
    have saved := ReferentVersions.captured h.laws cov formal root
      (parameter_root (CallWriteApart.formed_roots formed) formal root) capture
    obtain ⟨stored, contents, _⟩ := current d held rootTy formal saved
      (by rw [root, Option.bind_some]; exact parts.verTy)
    have loc : v.place target.root = some base := by rw [cov.2.1]; exact place
    have below : ∀ q ∈ heldPlaces e.held, ∃ path, BelowCut rows d held q path := by
      intro q mem
      obtain ⟨_, _, _, placed⟩ := (locations (List.ne_nil_of_mem mem)).1 q mem
      exact cuts held saved q mem placed
    exact Returns.whole_formal (a := a1) (t := target) h.laws bareRow formal root loc capture parts.held
      contents version (tracked_of_places tracked below) content cap here
      locs within below

/-- Compare an arbitrary host replay. Only the nonempty case needs
the ordered targets. The ending bindings may differ from the ones that
gave the actual arguments. -/
theorem host_apart_after (h : DescribePremises w permits src env start received)
    (covered : RunsCovered) (free : RaceFreeRuns (R.started src start received) env)
    (frames : FramesAgree) (reachRows : ParametersReachStorage) (led : EveryDescribed CallLed)
    (selects : EveryDescribed SelectsReferences)
    {m : Machine SourcePt} {f : Frame SourcePt}
    (so : DescribedSoFar (R := R) src env start received m prior)
    (row : CallRow R src prior s f.readAct made earlier g strand store events (.host fn args waits dest writes next))
    {q : SPt} {pre post : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)} {inputs out : SValuation → Prop} {a1 : ArrivalAt (R.setting src)}
    (at_ : ArgumentsAt R src made earlier s g q pre info post st inputs a1 out)
    (five : (SPt.of g.point).phase ≠ 5)
    (arguments : ArgumentsGiven R src made s g st pre info (R.reading src made earlier s g) inputs store events
      (.host fn args waits dest writes next) a1 out)
    {params : List (RootEntry (R.setting src).toRelSetting)}
    {sig : EntrySig (R.setting src)} {ty : (R.setting src).Ty} {written : List (R.setting src).Ty}
    {targets : List (Place × (R.setting src).Ty)}
    (passed : HostPassed (R.setting src) sig args writes params targets)
    (captures : EntryArguments.Captures sig a1.store params)
    (given : ∀ v, out v → CoversUnder (R.setting src) (st.applyAll pre) a1 v →
      ReturnArgs (R.setting src) (st.applyAll pre) info v params)
    (declared : R.declaration src fn = some (sig, ty, written))
    (callee : info.callee = sig.fn)
    (whole : ∀ w ∈ (R.setting src).rowWrites info.callee, w.2 = { path := [] })
    (places : writes = ((R.setting src).rowWrites info.callee).flatMap fun p => selectedBy params p.1)
    (resolve : (R.setting src).rowWrites info.callee ≠ [] →
      HostWriteSources (R := R) (src := src) st pre (R.reading src made earlier s g) inputs info a1 out params)
    {v : SValuation} (hv : out v) (cov : CoversUnder (R.setting src) (st.applyAll pre) a1 v)
    {a2 : ArrivalAt (R.setting src)} {ending : List (RootEntry (R.setting src).toRelSetting)} :
    let state := st.applyAll pre
    let ws := callPlaces (R.setting src) state info v a1.store
    TakenAfter R src (m :: prior) s made earlier g store events (.host fn args waits dest writes next)
      ws a1 a2 ending atEnd →
    (ws ≠ [] → Returns.LookupCrossings state a1 a2 ws) →
    (ws ≠ [] → Returns.WrittenObservations state a1 a2 ws) →
    (∀ x ∈ ws, PlaceApart state a2 x.1 x.2 true) ∧ lookupsKept state a1 a2 ws = true := by
  intro state ws taken crossing observations
  let call : Returns.ArgumentsMade R src := ⟨s, made, earlier, g, q, pre, info, post, st, inputs, a1, out, row.ready, at_⟩
  refine call.apart_replayed h frames reachRows covered acceptedCodeFormed free (soFar_before so row.before)
    hv cov taken.toReplayedWrites crossing observations ?_
  intro nonempty _ physical lookups
  have writtenRow : (R.setting src).rowWrites info.callee ≠ [] := by
    intro empty
    apply nonempty
    change ws = []
    simp [ws, callPlaces, callWrites, empty]
  obtain ⟨formed, transfer⟩ := CallWriteApart.call_formed h.accepts h.reads at_.into at_.state
  obtain ⟨well, _⟩ := transfer_covers covered R src h.accepts h.reads h.laws h.sound
    (post := []) (by rw [List.append_nil]; exact transfer) at_.state (traced_run at_.traced) at_.taken
  have one := resolved_host_writes h covered free led selects so row at_ five arguments passed captures
    given well whole (resolve writtenRow)
  have order : ws.map Prod.snd = writes :=
    (ordered_places well formed (given v hv cov) whole (one v hv cov)).trans places.symm
  exact typed_after_host_outcome h free covered frames reachRows led selects so row at_ five well hv cov
    passed (given v hv cov) captures arguments callee declared order taken physical lookups

/-- Replay before deriving separation, lookup preservation and formal
observations. The latter use the caller's trace and the same replayed
writes as the type proof, with no callee frame. -/
theorem written_kept (h : DescribePremises w permits src env start received)
    (covered : RunsCovered) (free : RaceFreeRuns (R.started src start received) env)
    (frames : FramesAgree) (reachRows : ParametersReachStorage) (led : EveryDescribed CallLed)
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
    ((R.setting src).rowWrites info.callee ≠ [] →
      HostWriteSources (R := R) (src := src) st pre (R.reading src made earlier s g) inputs
        info a1 out params) →
    StoreKept R src (m :: prior) s made earlier g store events (.host fn args waits dest writes next)
      state info a1 out a2 params result atEnd a2.history := by
  intro state a2 resolve
  obtain ⟨formed, transfer⟩ := CallWriteApart.call_formed h.accepts h.reads at_.into at_.state
  obtain ⟨well, folds, u, hu, cu⟩ := transfer_covers covered R src h.accepts h.reads h.laws h.sound
    (post := []) (by rw [List.append_nil]; exact transfer) at_.state (traced_run at_.traced) at_.taken
  obtain ⟨_, ordinary, _, bare, _⟩ := agree.host fn names false kind
  have same : info.contract = sig.contract := by
    rw [contract, agree.contract, ordinary]
    simp [Contract.promising]
  have noReads := host_no_reads (info := info) (by rw [ctx]; exact agree.supplied) same
    (agree.hostStable fn names false kind)
  by_cases empty : (R.setting src).rowWrites info.callee = []
  · have noneWritten : writes = [] := by rw [places, empty, List.flatMap_nil]
    have unchanged : a2 = { a1 with history := R.history src atEnd.trace } := by
      simp [a2, noneWritten, hostWritten]
    rw [unchanged]
    exact read_only_kept ended kind agree callee empty noReads folds
      (InPlaceCalls.covered_typed h.laws well (CallWriteApart.formed_roots formed) cu)
      given (fun v _ _ => checked v) result
  have resolve := resolve empty
  have reach := newest_reached (soFar_before so row.before).execution
  have initially := arguments.2.2.2.2.1
  have whole : ∀ w ∈ (R.setting src).rowWrites info.callee, w.2 = { path := [] } := by
    rw [callee]
    exact bare
  have one := resolved_host_writes h covered free led selects so row at_ five arguments passed captures
    given well whole resolve
  have order : ∀ v, out v → CoversUnder (R.setting src) state a1 v →
      (callPlaces (R.setting src) state info v a1.store).map Prod.snd = writes :=
    fun v hv cov => (ordered_places well formed (given v hv cov) whole (one v hv cov)).trans places.symm
  have taken : ∀ v, out v → CoversUnder (R.setting src) state a1 v →
      TakenAfter R src (m :: prior) s made earlier g store events (.host fn args waits dest writes next)
        (callPlaces (R.setting src) state info v a1.store) a1 a2 params atEnd := by
    intro v hv cov
    exact taken_after_writes h free reach row initially ended (order v hv cov) kept actual
  refine ⟨(taken u hu cu).same, given, ?_, ended, rfl, fun e _ read => (noReads.through e.name read).elim,
    fun v hv cov => (taken v hv cov).taken, fun _ _ => rfl⟩
  intro v hv cov available
  have here := taken v hv cov
  obtain ⟨last, lookups, _⟩ := (apart s f ready arrived made earlier g strand store events _ row q pre info post
    st inputs a1 out at_ v hv cov).2 a2 params atEnd here
  have puts := (replay_writes h free reach row initially kept actual).1
  have typed := typed_after_host h free covered frames reachRows led selects so row at_ five well hv cov passed
    (given v hv cov) captures arguments (a2 := a2) (callee.trans agree.name.symm) fit puts
    (order v hv cov) here last lookups
  let call : Returns.ArgumentsMade R src := ⟨s, made, earlier, g, q, pre, info, post, st, inputs, a1, out, row.ready, at_⟩
  have observations := call.observations h covered free (soFar_before so row.before) frames reachRows hv cov
    here.toReplayedWrites
  refine Returns.returned apart ready arrived row at_ hv cov a2.history ?_ here (checked v) (one v hv cov)
    (Returns.shown_alike h.laws cov (CallWriteApart.formed_roots formed) observations) typed
    (fun x ty z hz => (folds x ty z hz).1) (host_read_sources noReads available state v)
  · intro op hop
    rw [callee, agree.hostNoRow fn names false kind] at hop
    cases hop

end Kernel.DescribeProof.HostCalls
