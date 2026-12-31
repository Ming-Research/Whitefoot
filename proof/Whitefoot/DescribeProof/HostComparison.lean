module

public import Whitefoot.DescribeProof.HostEffects
public import Whitefoot.DescribeProof.HostCuts
public import Whitefoot.DescribeProof.HostInputs
public import Whitefoot.OwnProofs.CallReplay
public import Whitefoot.CallProof.Covers
public import Whitefoot.CallProof.RowPaths
public import Whitefoot.ViewsProof.Arguments
public import Whitefoot.DescribeProof.HostTargets
public import Whitefoot.DescribeProof.EntryArguments
public import Whitefoot.DescribeProof.Returns.Signature
public import Whitefoot.SafetyProof.SelectedLanding

/-! # Comparing host references at the calling turn

The suffix in CallRow identifies the turn even if two machines have
equal stores. CallsAt uses the activation of the frame itself. On a
launch-free prefix the source reading uses that same activation.
-/

@[expose] public section


namespace Kernel.DescribeProof.HostCalls

open CallProof PrefixInduction EntryArguments StateProof ReadyArrivalsProof

/-- The executed control fixes both the declaration name and its waiting
mode. A tail site can carry the same call metadata but cannot run a host. -/
theorem host_boundary {C T K : Type} [Code C SourcePt] {c : C} {prog : Prog T K}
    {r : Realization T SourcePt} {pt : SourcePt} {act : ActId} {fn : String} {i : Nat}
    {f : Fn T K} {b : BodyView T} {site : CallSite}
    {reach : StrandReach} {initial store : Store} {events : List RowEvent}
    {host : HostFn} {args : List Owned} {waits : Bool} {dest : Place} {writes : List Place} {next : SourcePt}
    (nodes : CallNodesRealized c prog r) (node : AtNode prog r pt fn i f b)
    (call : (b.node i).callSite? = some site)
    (ran : execRow reach (Code.rowAt c pt act) initial [] =
      .ok store events (.host host args waits dest writes next)) :
    site.callee = host ∧ ∃ actual, boundaryOf prog host = some actual ∧ actual.waits = waits := by
  have realized := nodes pt act fn i f b node.site node.fn node.body
  have ne : i ≠ b.normalExit := by
    intro exit
    unfold NodeRealized at realized
    dsimp only at realized
    rw [if_pos exit] at realized
    rw [realized] at ran
    cases ran
  have ends := node_ends realized ne (by
    intro mode t eq
    rw [eq] at call
    cases call)
  rcases ends.exec ran with ⟨other, _, callee, atCall, lookup, kind⟩ |
      ⟨_, _, _, _, _, _, eq, _⟩ | ⟨_, eq, _⟩ | ⟨bad, _⟩
  · rw [atCall] at call
    have same : other = site := Option.some.inj call
    subst other
    rcases kind with ⟨_, result⟩ | ⟨_, _, _, _, result⟩
    · rcases result with ⟨_, _, _, _, eq⟩ | ⟨_, _, _, _, eq⟩
      · cases eq
        have name := CallProof.fn_name lookup
        exact ⟨name.symm, callee.boundary, by simp [boundaryOf, name, lookup], rfl⟩
      · cases eq
    · rcases result with ⟨_, _, _, eq, _⟩ | ⟨_, _, _, _, eq, _⟩ <;> cases eq
  · cases eq
  · cases eq
  · exact False.elim bad

theorem paths_at_host {R : Reader} {w : Witness R} {permits : HostPermits}
    {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    {ms : Nat → Machine SourcePt} {ss : Nat → StepSource} {n : Nat}
    (land : LandsOn w permits src env start received ms ss n)
    {s : StrandId} {act : ActId} {made : Machine SourcePt} {earlier : List (Machine SourcePt)}
    {g : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
    {host : HostFn} {args : List Owned} {waits : Bool} {dest : Place} {writes : List Place} {next : SourcePt}
    (row : CallRow R src (prior ms n) s act made earlier g strand store events
      (.host host args waits dest writes next))
    (e : EntryCall R.BodyTy) (reading : RunReading SourcePt R.OverlapPlace R.BodyTy) :
    letI := R.bodyTypes src
    let c := R.started src start received
    let r := w.realization src
    CallBasis (R.functions src) c r e (R.cells src) (R.answers src) w.views w.nodeOf.node w.callVal →
    (∀ j < n, CallsAt (R.functions src) c r (R.judges src) reading env e (R.cells src)
      (R.answers src) w.nodeOf.node w.callVal ms j) →
    (letI : PointReading SourcePt := PointReading.own SourcePt
     CoverTargetsHeldAt c env (R.functions src) r made) →
    ∀ fn i f b site actual, AtNode (R.functions src) r g.point fn i f b →
      (b.node i).callSite? = some site → boundaryOf (R.functions src) host = some actual →
      site.callee = host ∧ actual.waits = waits ∧ ComparedPathsApart r made g fn i site actual := by
  letI := R.bodyTypes src
  intro c r basis turns targets fn i f b site actual node call resolved
  obtain ⟨name, boundary, foundBoundary, modeEq⟩ :=
    host_boundary basis.laid.nodes node call (act := g.act) row.row
  obtain rfl := Option.some.inj (foundBoundary.symm.trans resolved)
  refine ⟨name, modeEq, ?_⟩
  rw [← name] at resolved
  obtain ⟨j, lt, eq, _, cut, _, _⟩ := land.earlier row.before
  subst made
  obtain ⟨live, st, found, _, pending, mode, rest⟩ := row.ready
  obtain rfl := Option.some.inj (row.running.symm.trans found)
  have run : RunningFrame c env (ms j) s strand g :=
    ⟨cut.inputs.path.reaches, live, row.running, pending, mode, rest⟩
  have plain := plainPoints_running (c := R.started src start received) (sourceJudged land.accepts)
    land.contexts.sites (sitesFollow_of_formed land.contexts.sites) land.rows.texts land.rows.once
    cut.launchFree (cut.launchAt _) run
  have own : g.readAct = @Frame.readAct SourcePt (PointReading.own SourcePt) g :=
    (SourcePt.reading_plain plain).1 g.act
  have judged := (turns j lt).comparedPathsApart basis targets run node call resolved
  constructor
  · simpa only [Realization.standsAt, Realization.placesAt, own] using judged.apart
  · simpa only [Realization.standsAt, Realization.selectedAt, Realization.placesAt, own] using judged.around
  · simpa only [Realization.standsAt, Realization.selectedAt, Realization.belowAt, own] using judged.below

/-- Specialize the judgment carried by the execution to the earlier
machine of this very row. The symbolic target must name the executed host. -/
theorem host_paths {R : Reader} {w : Witness R} {permits : HostPermits}
    {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (so : DescribedSoFar (R := R) src env start received m prior)
    {s : StrandId} {act : ActId} {made : Machine SourcePt} {earlier : List (Machine SourcePt)}
    {g : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
    {host : HostFn} {args : List Owned} {waits : Bool} {dest : Place} {writes : List Place} {next : SourcePt}
    (row : CallRow R src prior s act made earlier g strand store events
      (.host host args waits dest writes next))
    {fn : String} {i : Nat} {f : Fn R.BodyTy R.Clause} {b : BodyView R.BodyTy} {site : CallSite}
    (node : AtNode (R.functions src) (w.realization src) g.point fn i f b)
    (call : (b.node i).callSite? = some site) :
    letI := R.bodyTypes src
    site.callee = host ∧ ∃ actual, boundaryOf (R.functions src) host = some actual ∧
      actual.waits = waits ∧ ComparedPathsApart (w.realization src) made g fn i site actual := by
  letI := R.bodyTypes src
  have before := soFar_before so row.before
  obtain ⟨name, actual, found, modeEq⟩ :=
    host_boundary (h.calls.realizes free).1 node call (act := g.act) row.row
  refine ⟨name, actual, found, modeEq, ?_⟩
  obtain ⟨live, st, at_, _, pending, mode, rest⟩ := row.ready
  obtain rfl := Option.some.inj (row.running.symm.trans at_)
  exact h.hostPaths free made before.inOrder s strand g fn i f b site actual store events
    host args waits dest writes next ⟨newest_reached before.execution, live, row.running, pending, mode, rest⟩
    node call (by rw [name]; exact found) row.row

/-- Argument moves cannot remove storage still occupied by a captured
reference. This transfers constants and all observed places, including
the support of a frozen index, before comparing the host effects. -/
theorem captures_before {σ : StateSetting} {sig : EntrySig σ} {info : CallInfo σ}
    {st : State σ} {before : List (Act σ)} {a a1 : ArrivalAt σ}
    {inputs values : SValuation → Prop} {v : SValuation} {params : List (RootEntry σ.toRelSetting)}
    (acts : Formed.ArgumentActs before) (formed : st.actsFormed before = true)
    (taken : ActsTaken σ st before a a1 inputs values) (hv : values v)
    (whole : ∀ x ver p, Act.write x [] .consumed ver ∈ before → a.place x = some p → p.path = [])
    (order : info.sig.params = sig.params) (ret : ReturnArgs σ (st.applyAll before) info v params)
    (captured : Captures sig a1.store params) :
    Captures sig a.store params ∧ comparisonParts σ sig a.store params = comparisonParts σ sig a1.store params := by
  have kept : ∀ e ∈ params, FramesAlike.HeldAgree a.store a1.store e.held := by
    intro e he p hp
    rcases (ret.2.2 e he).2 with ⟨_, _, _, own, _⟩ | ⟨_, ty, _, _, _, ref, _⟩
    · rw [own] at hp
      cases hp
    have mem : (e.name, e.ty, true) ∈ sig.params := by
      rw [← order]
      simp only [CallInfo.sig, ← ret.1, List.map_map, Function.comp_def]
      exact List.mem_map.mpr ⟨e, he, by simp [ref]⟩
    obtain ⟨other, _, _, found, _, cap, _⟩ := captured e.name e.ty mem ty ref
    have eq : other = e := eq_of_name (·.name) (List.nodup_cons.mp ret.2.1).2
      (List.mem_of_find?_eq_some found) he (eq_of_beq (List.find?_some found))
    subst other
    obtain ⟨_, now⟩ := EntryFrame.captured_present cap p hp
    exact (PassedLive.operands_back acts formed taken ⟨v, hv⟩ whole now).trans now.symm
  refine ⟨?_, Returns.comparison_same sig kept (acts_keepConstants taken hv).2.2⟩
  intro x ty mem t ref
  obtain ⟨e, y, q, found, tp, cap, sel⟩ := captured x ty mem t ref
  exact ⟨e, y, q, found, tp, EntryFrame.captured_agree
    (fun p hp => (kept e (List.mem_of_find?_eq_some found) p hp).symm) cap, sel⟩

/-- Direct host calls compare their captures before the result is written.
The caller has no installation step in another frame. -/
theorem compared_at_arguments {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
    {σ : StateSetting} {sig : EntrySig σ} {params : List (RootEntry σ.toRelSetting)}
    {r : Realization T SourcePt} {made : Machine SourcePt} {g : Frame SourcePt}
    {fn : String} {i : Nat} {site : CallSite} {actual : Boundary T K} {o : OverlapAt T}
    {tyOf : T → σ.Ty} {a1 : ArrivalAt σ}
    (laws : StateLaws σ) (lawful : LawfulCells o.tc) (formed : sig.formed = true)
    (regions : SuppliedRegions sig tyOf actual o)
    (captures : Captures sig made.store params)
    (operands : Interpreted r made g fn i site actual sig tyOf o params)
    (judged : ComparedPathsApart r made g fn i site actual)
    (moves : comparisonParts σ sig made.store params = comparisonParts σ sig a1.store params) :
    comparedApart σ sig a1.store params [] = true := by
  obtain ⟨rt, v, ch, positions, typed, paths⟩ := operands
  have parts := supplied_parts (σ := σ) (sig := sig) (params := params) (rt := rt)
    (EntryApart.argumentsTyped_of_laws laws) lawful formed regions positions captures typed
  have checked := direct_apart (σ := σ) (sig := sig) (params := params) judged paths parts
  unfold comparedApart at checked ⊢
  rw [← moves]
  exact checked

private theorem signature_params {R : Reader} {src : SourceProgram} {t : CallTarget}
    {sig : EntrySig (R.setting src)} {ty : (R.setting src).Ty} {written : List (R.setting src).Ty}
    {d : DeclaredFn (R.setting src)} {info : CallInfo (R.setting src)}
    (agree : DeclarationAgrees R src t sig ty written d) (ctx : info.ctx = d.ctx) :
    info.sig.params = sig.params := by
  unfold CallInfo.sig
  simp only [ctx, agree.types, List.map_map]
  refine (List.map_congr_left fun p hp => ?_).trans (List.map_id sig.params)
  show (p.1, p.2.1, ((R.setting src).referent p.2.1).isSome) = p
  rw [agree.referents p hp]

/-- The call signature omits the range table. Transfer the comparison
using the actual declaration and the clauses of its reference parameters. -/
theorem compared_signature {R : Reader} {src : SourceProgram} {t : CallTarget}
    {sig : EntrySig (R.setting src)} {ty : (R.setting src).Ty} {written : List (R.setting src).Ty}
    {d : DeclaredFn (R.setting src)} {info : CallInfo (R.setting src)}
    {params : List (RootEntry (R.setting src).toRelSetting)} {store : Store}
    {host : HostFn} {names : List String}
    (agree : DeclarationAgrees R src t sig ty written d) (kind : t.kind = .host host names false)
    (callee : info.callee = t.name) (contract : info.contract = d.contract) (ctx : info.ctx = d.ctx)
    (clauses : ParameterClausesAgree sig d)
    (checked : comparedApart (R.setting src) sig store params = true) :
    comparedApart (R.setting src) info.sig store params [] = true := by
  have order := signature_params (info := info) agree ctx
  have same : info.contract = sig.contract := by
    rw [contract, agree.contract, (agree.host host names false kind).2.1]
    simp [Contract.promising]
  unfold comparedApart at checked ⊢
  rw [Returns.comparison_signature (other := info.sig) agree.formed order
    (callee.trans agree.name.symm) same]
  · exact checked
  · rintro ⟨x, ty, ref⟩ mem flag k member
    change ref = true at flag
    subst ref
    change (invariantPositions _ info.ctx).filterMap (carriedAt _ x k) = _
    rw [ctx]
    exact clauses x ty mem k member

/-- The update's old value occupies the first slot in the call view.
Only the explicit operands occur in the checked event's argument walk. -/
private theorem event_arguments {C P T : Type} [Code C P] [DecidableEq T]
    {r : RowDone C P T} {dest : Place} {writes : List Place} (hc : HostPlaces.HostCall r dest writes) :
    ∃ xs, hc.e.madeCall r.context = some (hc.f, xs, callOffset hc.e) ∧
      ∀ (i : Nat) p, (CallAccess.callActuals hc.e)[i]? = some (.ref p) →
        xs[i + callOffset hc.e]? = some (.ref p) := by
  rcases hc.kind with ⟨args, _, ev, _⟩ | ⟨p, args, _, ev, _⟩
  · rw [ev]
    exact ⟨args, rfl, fun _ _ h => h⟩
  · rw [ev]
    exact ⟨.own (.use p (if targetConsumed r.context p then .move else .bare)) :: args,
      rfl, fun _ _ h => h⟩

/-- The same location used in the comparison gives the caller's
write entry for each place the callee's row selects. -/
def HostSelectedWrite (caller callee : List RowEntry) (store : Store) (act : ActId)
    (name : String) (u : Held) (root : SRoot) : Prop :=
  ∀ item ∈ callee, item.cat = .writes → item.path.param = name →
    ∀ x, root = .refParam x → ∀ q ∈ heldRowPlaces item.path (some u),
      ∃ e ∈ caller, e.cat = .writes ∧ e.path.param = x ∧ UnderEntry store act e q

/-- A bare host effect selects a single reference or every element of
the range. Match the caller row before transporting its coverage. -/
theorem HostSelectedWrite.bare {R : Reader} {w : Witness R} {src : SourceProgram}
    {made : Machine SourcePt} {g : Frame SourcePt} {d : FormalReads}
    {caller callee : List RowEntry} {x : String} {u : Held} {root : SRoot}
    (selected : HostSelectedWrite caller callee made.store g.act x u root)
    {item : RowEntry} (mem : item ∈ callee) (write : item.cat = .writes)
    (name : item.path.param = x) (empty : item.path.steps = []) (atRoot : root = .refParam d.parameter)
    {i j : Nat} (node : w.nodeOf g.point = some (i, j))
    {body : Body R.BodyTy} (code : (R.bodies src)[i]? = some body) (same : body.row = caller) :
    HostCallerCoverage w src made g d u := by
  refine ⟨i, j, body, node, code, ?_⟩
  intro p hp
  rw [same]
  apply selected item mem write name d.parameter atRoot p
  cases u with
  | owned => cases hp
  | ref q keys =>
    rw [heldRowPlaces_ref]
    simpa [RowPath.below, empty, Place.below] using (show p ∈ [q] from hp)
  | range b es keys =>
    rw [heldRowPlaces_range, empty]
    exact hp

open CallAccess (callActuals) in
theorem selected_write {C P T : Type} [Code C P] [DecidableEq T] (r : RowDone C P T)
    {dest : Place} {writes : List Place} (hc : HostPlaces.HostCall r dest writes)
    {i : Nat} {x : String} {t : T} {p : RPlace T} {u : Held} {l : Loc T}
    (slot : hc.cb.params[i + callOffset hc.e]? = some (x, t, .ref))
    (actual : (callActuals hc.e)[i]? = some (.ref p)) (typed : TypedArgument r.context t p)
    (selected : SelectedArgument r.context (r.R.val r.m r.f) r.store r.f.act
      (stateBeforeLast r.context r.input r.node.evs) p u)
    (loc : l ∈ resolve (stateBeforeLast r.context r.input r.node.evs) p)
    (holds : argLocHolds r.R.tc (r.R.val r.m r.f) r.store r.f.act l (u.targets.getD []) u.base = true) :
    HostSelectedWrite r.b.row hc.cb.row r.m.store r.f.act x u l.root := by
  intro item mem write name y root q hq
  have row : RowActual r.context (r.R.val r.m r.f) r.m.store r.store r.f.act
      (stateBeforeLast r.context r.input r.node.evs) hc.cb (callActuals hc.e) (callOffset hc.e) item i p u :=
    ⟨⟨t, by rw [name]; exact slot, typed⟩, actual, selected⟩
  have sub := row.substituted mem
  rw [write] at sub
  have found : l.extend (item.path.steps.map RowStep.toStepR) ∈
      resolve (stateBeforeLast r.context r.input r.node.evs) (item.path.subst p) := by
    rw [RowComparison.resolve_row_subst]
    exact List.mem_map_of_mem loc
  have under := (r.reached.attributedWrites r.body r.atNode r.state hc.last hc.called i _ sub).2 _ found
  have stored := r.passedStored hc.last hc.callee hc.body mem write row loc holds hq
  have start : (l.extend (item.path.steps.map RowStep.toStepR)).known.root = .refParam y := by
    cases l <;> exact root
  obtain ⟨e, he, cat, atRoot, z, hz, covers⟩ := selectedEntry under stored (.inr ⟨y, start⟩)
  rw [heldRowPlaces_same e.path ((r.comparisonAt r.finalBoundary).2 _)] at hz
  exact ⟨e, he, cat, SRoot.refParam.inj (atRoot.symm.trans start), z, hz, covers⟩

/-- The physical operand at this index selects a location named by a
path of the actual site, even if the resulting element list is empty. -/
def HostSelections (caller callee : List RowEntry) {R : Reader} (w : Witness R) (src : SourceProgram) (m : Machine SourcePt)
    (g : Frame SourcePt) (store : Store) (fn : String) (i : Nat) (site : CallSite)
    (sig : EntrySig (R.setting src)) (params : List (RootEntry (R.setting src).toRelSetting)) : Prop :=
  ∀ (k : Nat) x ty rty u, sig.params[k]? = some (x, ty, true) → (R.setting src).referent ty = some rty →
    (params.map (·.held))[k]? = some u → u.targets.isSome = true →
    ∃ paths path l ts, site.args[k]? = some (.ref paths) ∧ path ∈ paths ∧
      (R.nodeStates src fn i).resolve path = some l ∧ u.targets = some ts ∧
      argLocHolds (R.cells src) (w.callVal m g) store g.act l ts u.base = true ∧
      HostSelectedWrite caller callee m.store g.act x u l.root ∧
      ∀ actual, boundaryOf (R.functions src) site.callee = some actual →
        actual.params.findIdx? (·.name == x) = some k →
        (x, []) ∈ actual.entriesOf .writes → BareWrite callee x

/-- Keep the path and the physical write together. The formal used by
the symbolic target must still be identified with this location's root. -/
def HostWrittenArgument {R : Reader} (w : Witness R) (src : SourceProgram)
    (m : Machine SourcePt) (g : Frame SourcePt) (store : Store) (fn : String)
    (i : Nat) (site : CallSite) (params : List (RootEntry (R.setting src).toRelSetting))
    (e : RootEntry (R.setting src).toRelSetting) : Prop :=
  ∃ (k : Nat) paths path l ts, params[k]? = some e ∧ site.args[k]? = some (.ref paths) ∧ path ∈ paths ∧
    (R.nodeStates src fn i).resolve path = some l ∧ e.held.targets = some ts ∧
    argLocHolds (R.cells src) (w.callVal m g) store g.act l ts e.held.base = true ∧
    ∀ d : FormalReads, l.root = .refParam d.parameter → HostCallerCoverage w src m g d e.held

/-- Both rows belong to the completed host event. The callee index is
the host declaration's index, with no callee frame in the trace. -/
def HostWriteSites {R : Reader} (w : Witness R) (src : SourceProgram) (m : Machine SourcePt)
    (g : Frame SourcePt) (store : Store) (events : List RowEvent) (ctl : Control SourcePt)
    (sig : EntrySig (R.setting src)) (params : List (RootEntry (R.setting src).toRelSetting)) : Prop :=
  ∃ r : RowDone (Started SiteCode) SourcePt R.BodyTy, ∃ dest writes, ∃ hc : HostPlaces.HostCall r dest writes,
    r.m = m ∧ r.f = g ∧ r.store = store ∧ r.events = events ∧ r.ctl = ctl ∧
    w.nodeOf g.point = some (r.fn, r.j) ∧ (R.bodies src)[r.fn]? = some r.b ∧
    (R.bodies src)[hc.f]? = some hc.cb ∧ HostReferenceParameters w src hc.f hc.cb sig ∧
    HostReferencesAt params hc.hs ∧ ∃ fn n f b site,
      AtNode (R.functions src) (w.realization src) g.point fn n f b ∧ (b.node n).callSite? = some site ∧
      site.callee = sig.fn ∧ HostSelections r.b.row hc.cb.row w src m g store fn n site sig params ∧
      ∀ e ∈ params, e.held.targets.isSome = true → ∀ region,
        (e.name, region) ∈ (R.setting src).rowWrites sig.fn →
          HostWrittenArgument w src m g store fn n site params e

private theorem first_named {α β : Type} (left : α → String) (right : β → String)
    {x : String} {e : α} {xs : List α} {ys : List β}
    (names : xs.map left = ys.map right) (found : xs.find? (fun a => left a == x) = some e) :
    ∃ k, ys.findIdx? (fun b => right b == x) = some k ∧ xs[k]? = some e := by
  induction xs generalizing ys with
  | nil => cases found
  | cons a as_ ih =>
    cases ys with
    | nil => cases names
    | cons b bs =>
      simp only [List.map_cons, List.cons.injEq] at names
      obtain ⟨same, tail⟩ := names
      cases hit : left a == x with
      | true =>
        simp only [List.find?_cons, hit, ↓reduceIte, Option.some.injEq] at found
        exact ⟨0, by simp [List.findIdx?_cons, ← same, hit], by simp [found]⟩
      | false =>
        simp only [List.find?_cons, hit, Bool.false_eq_true, ↓reduceIte] at found
        obtain ⟨k, index, value⟩ := ih tail found
        exact ⟨k + 1, by simp [List.findIdx?_cons, ← same, hit, index], value⟩

/-- A declared host write has no suffix. Relate it to the event by the
complete argument index, even if the argument has no physical elements. -/
theorem HostSelections.written {R : Reader} {w : Witness R} {src : SourceProgram}
    {m : Machine SourcePt} {g : Frame SourcePt} {store : Store} {fn : String}
    {i : Nat} {site : CallSite} {sig : EntrySig (R.setting src)}
    {params : List (RootEntry (R.setting src).toRelSetting)} {caller callee : List RowEntry}
    (selected : HostSelections caller callee w src m g store fn i site sig params)
    {args : List Owned} {writes : List Place} {targets : List (Place × (R.setting src).Ty)}
    {idx j : Nat} (node : w.nodeOf g.point = some (idx, j))
    {body : Body R.BodyTy} (code : (R.bodies src)[idx]? = some body) (same : body.row = caller)
    (passed : HostPassed (R.setting src) sig args writes params targets)
    (formed : sig.formed = true) (unique : (params.map (·.name)).Nodup)
    (whole : ∀ w ∈ (R.setting src).rowWrites sig.fn, w.2 = { path := [] })
    {actual : Boundary R.BodyTy R.Clause} (lookup : boundaryOf (R.functions src) site.callee = some actual)
    (names : sig.params.map (·.1) = actual.params.map (·.name))
    (regions : actual.regionsRead (R.setting src) sig.fn = true) :
    ∀ e ∈ params, e.held.targets.isSome = true → ∀ region,
      (e.name, region) ∈ (R.setting src).rowWrites sig.fn →
        HostWrittenArgument w src m g store fn i site params e := by
  intro e he ref region listed
  have order : params.map (·.name) = actual.params.map (·.name) := by
    simp only [← names, ← passed.1, List.map_map, Function.comp_def]
  obtain ⟨k, index, entry⟩ := first_named (xs := params) (ys := actual.params) (x := e.name)
    (·.name) (·.name) order (FormsProof.lookup_named unique he)
  have param : sig.params[k]? = some (e.name, e.ty, true) := by
    rw [← passed.1, List.getElem?_map, entry, Option.map_some, ref]
  obtain ⟨ty, refers⟩ := Option.isSome_iff_exists.mp
    (EntrySig.formed_refs formed _ (List.mem_of_getElem? param))
  obtain ⟨paths, path, l, ts, arg, mem, loc, targetsAt, holds, writtenAt, bare⟩ :=
    selected k e.name e.ty ty e.held param refers (by simp only [List.getElem?_map, entry, Option.map_some]) ref
  unfold Boundary.regionsRead at regions
  obtain ⟨steps, member, written⟩ := regionsWritten_left (Bool.and_eq_true_iff.mp regions).2 listed
  have empty : region = { path := [] } := whole _ listed
  rw [empty] at written
  unfold writtenAs at written
  have nil := of_decide_eq_true written
  change steps.map declaredStep = [] at nil
  have zero : steps = [] := by simpa using nil
  subst steps
  obtain ⟨item, inRow, write, name, emptyPath⟩ := bare actual lookup index member
  exact ⟨k, paths, path, l, ts, entry, arg, mem, loc, targetsAt, holds, fun d root =>
    writtenAt.bare (d := d) inRow write name emptyPath root node code same⟩

/-- Read the same argument by parameter name and by position. In particular,
an empty range has a selection even though it has no first element. -/
theorem HostSelections.named {R : Reader} {w : Witness R} {src : SourceProgram}
    {m : Machine SourcePt} {g : Frame SourcePt} {store : Store} {fn : String}
    {i : Nat} {site : CallSite} {sig : EntrySig (R.setting src)}
    {params : List (RootEntry (R.setting src).toRelSetting)}
    {caller callee : List RowEntry} (selected : HostSelections caller callee w src m g store fn i site sig params)
    {args : List Owned} {writes : List Place} {targets : List (Place × (R.setting src).Ty)}
    (passed : HostPassed (R.setting src) sig args writes params targets) (formed : sig.formed = true)
    {T K : Type} {actual : Boundary T K} (names : sig.params.map (·.1) = actual.params.map (·.name))
    {x : String} {cap : Sel} (lookup : targetOf (σ := R.setting src) params x = some cap) :
    ∃ paths path l, actual.argument site.args x = some (.ref paths) ∧ path ∈ paths ∧
      (R.nodeStates src fn i).resolve path = some l ∧
      argLocHolds (R.cells src) (w.callVal m g) store g.act l cap.places cap.base? = true := by
  unfold targetOf at lookup
  obtain ⟨e, found, sel⟩ := Option.bind_eq_some_iff.mp lookup
  have name : e.name = x := eq_of_beq (List.find?_some found)
  have order : params.map (·.name) = actual.params.map (·.name) := by
    simp only [← names, ← passed.1, List.map_map, Function.comp_def]
  obtain ⟨k, index, entry⟩ := first_named (xs := params) (ys := actual.params) (x := x)
    (·.name) (·.name) order found
  have shape : e.held.targets = some cap.places ∧ e.held.base = cap.base? := by
    cases h : e.held <;> rw [h] at sel <;> cases sel <;> exact ⟨rfl, rfl⟩
  have ref : e.held.targets.isSome = true := by rw [shape.1]; rfl
  have param : sig.params[k]? = some (x, e.ty, true) := by
    rw [← passed.1, List.getElem?_map, entry, Option.map_some, ref, name]
  obtain ⟨ty, refers⟩ := Option.isSome_iff_exists.mp
    (EntrySig.formed_refs formed _ (List.mem_of_getElem? param))
  obtain ⟨paths, path, l, ts, arg, mem, resolved, places, holds, _⟩ :=
    selected k x e.ty ty e.held param refers (by simp only [List.getElem?_map, entry, Option.map_some]) ref
  rw [Option.some.inj (places.symm.trans shape.1), shape.2] at holds
  exact ⟨paths, path, l, by simpa only [Boundary.argument, index, Option.bind_some] using arg, mem, resolved, holds⟩

/-- An exact operand has a concrete selection in the row store.
For a page the capture can be a prefix of the selected elements. -/
theorem host_exact_stands {T : Type} [DecidableEq T] {tc : TypeCells T}
    {val : Valuation} {store : Store} {act : ActId} {p : RPlace T} {cap : Sel}
    (holds : argLocHolds tc val store act (.path p) cap.places cap.base? = true)
    (saved : Nat × String → Option Sel) :
    ∃ walk, LocStands tc val store act saved (.path p) walk ∧ cap.IsPrefix walk := by
  have plain := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp holds).1).1).1
  obtain ⟨selected, bounded⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp holds).2
  have ready : p.heldAt tc val store act = true := by
    change (!p.hasDeref && boundsHold tc val store act p && shapedAlong tc val store act p) = true
    rw [Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨plain, (Bool.and_eq_true_iff.mp bounded).1⟩, (Bool.and_eq_true_iff.mp bounded).2⟩
  unfold locSelects at selected
  cases found : concretize tc val store act p with
  | none => simp [found] at selected
  | some walk =>
    refine ⟨walk, ⟨ready, rfl, found⟩, Sel.matchesCapture_prefix (steps := p.steps) ?_⟩
    simpa [found] using selected

/-- A successful exact walk at the symbolic argument arrival survives
back to the start of the row. The root of a reference parameter or a
state handle is read from the same binding before the moves. -/
theorem exact_before_arguments {σ : StateSetting} {st : State σ} {before : List (Act σ)}
    {a a1 : ArrivalAt σ} {inputs values : SValuation → Prop}
    (acts : Formed.ArgumentActs before) (formed : st.actsFormed before = true)
    (taken : ActsTaken σ st before a a1 inputs values) (inhabited : ∃ v, values v)
    (whole : ∀ x ver p, Act.write x [] .consumed ver ∈ before → a.place x = some p → p.path = [])
    {T : Type} [DecidableEq T] {tc : TypeCells T} {val : Valuation} {act : ActId}
    {saved : Nat × String → Option Sel} {p : RPlace T} {walk : Sel}
    (law : LawfulCells tc) (after : LocStands tc val a1.store act saved (.path p) walk) :
    LocStands tc val a.store act saved (.path p) walk := by
  obtain ⟨r, ts⟩ := p
  obtain ⟨nd, z, root, steps⟩ := steps_of_stands (r := r) (ts := ts)
    (tc := tc) (val := val) (st := a1.store) (act := act) (x := walk) ⟨after.held, after.select⟩
  have prior : rootSel a.store act r = some z := by
    have kept : ∀ b h, a1.store.root? b = some h → a.store.root? b = some h := by
      intro b h found
      exact PassedLive.operands_back (q := ⟨b, []⟩) acts formed taken inhabited whole found
    cases r with
    | binding | constant => exact root
    | refParam x =>
      cases h : a1.store.root? (.binding act (entryName x)) with
      | none => simp [rootSel, h] at root
      | some u => simpa only [rootSel, kept _ _ h, h] using root
    | state x =>
      cases h : a1.store.root? (.binding act x) with
      | none => simp [rootSel, h] at root
      | some u => simpa only [rootSel, kept _ _ h, h] using root
  have earlier := PassedLive.operands_before (fun s => stepsFrom tc val s z ts = some walk)
    (fun put full => CallReplay.steps_before_move law put full nd) acts formed taken inhabited whole steps
  have stands := stands_of_steps nd prior earlier
  exact ⟨stands.1, rfl, stands.2⟩

/-- When a destination was not emptied the argument store and the
completed row agree at every root. For an update with a hole, require
the starting selection to survive. An interior take can change a
sibling in the same root, so allow replay of a checked walk there. -/
theorem exact_from_row {σ : StateSetting} {st : State σ} {before : List (Act σ)}
    {a a1 : ArrivalAt σ} {inputs values : SValuation → Prop}
    (acts : Formed.ArgumentActs before) (formed : st.actsFormed before = true)
    (taken : ActsTaken σ st before a a1 inputs values) (inhabited : ∃ v, values v)
    (whole : ∀ x ver p, Act.write x [] .consumed ver ∈ before → a.place x = some p → p.path = [])
    {T : Type} [DecidableEq T] {tc : TypeCells T} {val : Valuation} {act : ActId}
    {store : Store} {dest : Place} {p : RPlace T} {cap : Sel}
    (law : LawfulCells tc) (same : BodyStoresAgree a1.store store [dest])
    (holds : argLocHolds tc val store act (.path p) cap.places cap.base? = true)
    (hole : store.get? dest = none → ∀ z, rootSel store act p.root = some z →
      rootSel a1.store act p.root = some z ∧
        (z.RootsIn (fun r => store.root? r = a1.store.root? r) ∨
          ∃ rt, CallReplay.Clear tc rt a1.store store dest ∧
            ∀ y, stepsFrom tc val store z p.steps = some y → CallReplay.Walk tc val store rt z p.steps y))
    (saved : Nat × String → Option Sel) :
    ∃ walk, LocStands tc val a.store act saved (.path p) walk ∧ cap.IsPrefix walk := by
  obtain ⟨walk, last, leading⟩ := host_exact_stands (cap := cap) holds saved
  refine ⟨walk, exact_before_arguments acts formed taken inhabited whole law ?_, leading⟩
  obtain ⟨r, ss⟩ := p
  have now : (⟨r, ss⟩ : RPlace T).Stands tc val store act walk := ⟨last.held, last.select⟩
  have prior : (⟨r, ss⟩ : RPlace T).Stands tc val a1.store act walk := by
    obtain ⟨nd, z, hz, steps⟩ := steps_of_stands now
    by_cases empty : store.get? dest = none
    · obtain ⟨start, sameRoots | ⟨rt, clear, checked⟩⟩ := hole empty z hz
      · refine stands_alike now rfl rfl ?_
        intro other selected
        obtain rfl := Option.some.inj (hz.symm.trans selected)
        exact ⟨start, sameRoots⟩
      · exact stands_of_steps nd start ((checked walk steps).before law clear).steps
    have roots : ∀ b, store.root? b = a1.store.root? b := by
      intro b
      exact (same.single_read ⟨b, []⟩ fun gone => (empty gone).elim).symm
    refine stands_alike now rfl rfl ?_
    intro other selected
    exact ⟨(root_same roots act r).symm.trans selected, fun _ _ => roots _, fun _ _ => roots _⟩
  exact ⟨prior.1, rfl, prior.2⟩

theorem host_node {R : Reader} {w : Witness R} {permits : HostPermits}
    {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    (h : DescribePremises w permits src env start received)
    (r : RowDone (Started SiteCode) SourcePt R.BodyTy) (run : r.R = (w.realized src env start received).run)
    {dest : Place} {writes : List Place} (hc : HostPlaces.HostCall r dest writes)
    {host : HostFn} {args : List Owned} {waits : Bool} {next : SourcePt}
    (ctl : r.ctl = .host host args waits dest writes next)
    {sig : EntrySig (R.setting src)} {params : List (RootEntry (R.setting src).toRelSetting)}
    (declared : HostReferenceParameters w src hc.f hc.cb sig)
    (order : ∀ last hs, r.node.evs.getLast? = some last →
      hostPassed r.context (r.R.val r.m r.f) r.store r.f.act last args = some hs → HostReferencesAt params hs) :
    ∃ fn i f b site, AtNode (R.functions src) (w.realization src) r.f.point fn i f b ∧
      (b.node i).callSite? = some site ∧ HostSelections r.b.row hc.cb.row w src r.m r.f r.store fn i site sig params := by
  letI := R.bodyTypes src
  have all : argumentsAgree r.R.tc r.R.pr r.R.prog (R.functions src) (R.nodeStates src) w.views = true := by
    rw [run]
    exact (ViewsProof.clauses h.ownership.views.agree.program).arguments
  unfold argumentsAgree at all
  have last := atLastEvent (R := r.R) all r.body r.atNode r.state hc.last
  obtain ⟨xs, made, index⟩ := event_arguments hc
  obtain ⟨f, b, i, o, site, actual, view⟩ := ViewsProof.call_at last made
  obtain ⟨lookup, body, num, state⟩ := ViewsProof.viewAt_some view.view
  have point := r.point
  rw [run] at point
  refine ⟨w.views.name r.fn, i, f, b, site, ⟨?_, lookup, body⟩, view.makes, ?_⟩
  · rw [num]
    exact h.runs.1 _ _ _ point
  intro k x ty rty u param refers at_ ref
  obtain ⟨t, slot, _⟩ := declared k x ty rty param refers
  obtain ⟨j, p, pos, used, typed, selected, _⟩ := host_reference_at r hc ctl order slot at_ ref
  subst k
  obtain ⟨arg, found, same⟩ := view.same _ _ (index j p used)
  obtain ⟨paths, rfl, names, _⟩ := ViewsProof.ref_arg same
  obtain ⟨ts, l, targets, loc, holds⟩ := selected.location
  obtain ⟨path, mem, resolved⟩ := names l loc
  refine ⟨paths, path, l, ts, found, mem, ?_, targets, ?_, ?_, ?_⟩
  · rw [num]
    rw [state] at resolved
    exact resolved
  · change argLocHolds r.R.tc (r.R.val r.m r.f) r.store r.f.act l ts u.base = true at holds
    rw [run] at holds
    rw [show w.callVal r.m r.f = w.ownVal r.m r.f from h.runs.2.2 _ _]
    exact holds
  · apply selected_write r hc slot used typed selected loc
    simpa only [targets, Option.getD_some] using holds
  · intro boundary lookup position written
    have eq := Option.some.inj (lookup.symm.trans view.calls)
    subst boundary
    exact bare_of_effects slot used loc names found (view.effects _ _ hc.called) position written

/-- The argument evidence at one covered valuation, before identifying
the same operands at all valuations. -/
def HostArgumentsAt {σ : StateSetting} (st : State σ) (info : CallInfo σ)
    (a : ArrivalAt σ) (out : SValuation → Prop) (args : List Owned) (writes : List Place)
    (params : List (RootEntry σ.toRelSetting)) : Prop :=
  (∃ v, out v ∧ CoversUnder σ st a v ∧ ReturnArgs σ st info v params) ∧
  HostValuesAgree params args ∧
  writes = (σ.rowWrites info.callee).flatMap (fun p => selectedBy params p.1)

/-- Specialize the row proof at the caller before delivery. The
argument valuation and the last event belong to that same row. -/
theorem host_members_at (matchHost : HostReferencesMatch)
    {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    {m : Machine SourcePt} {prior earlier : List (Machine SourcePt)}
    (so : DescribedSoFar (R := R) src env start received m prior)
    (r : RowDone (Started SiteCode) SourcePt R.BodyTy)
    (run : r.R = (w.realized src env start received).run)
    (prefix_ : (r.m :: earlier) <:+ prior)
    {dest : Place} {writes : List Place} (hc : HostPlaces.HostCall r dest writes)
    {fn : HostFn} {args : List Owned} {waits : Bool} {next : SourcePt}
    (ctl : r.ctl = .host fn args waits dest writes next)
    {q : SPt} {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)} {inputs out : SValuation → Prop} {a1 : ArrivalAt (R.setting src)}
    (at_ : ArgumentsAt R src r.m earlier r.strand r.f q before info after st inputs a1 out)
    (five : (SPt.of r.f.point).phase ≠ 5)
    (given : ArgumentsGiven R src r.m r.strand r.f st before info (R.reading src r.m earlier r.strand r.f)
      inputs r.store r.events (.host fn args waits dest writes next) a1 out)
    {params : List (RootEntry (R.setting src).toRelSetting)}
    (initial : HostArgumentsAt (st.applyAll before) info a1 out args writes params) :
    HostReferencesIn params hc.hs := by
  obtain ⟨⟨v, hv, cov, ret⟩, owned, written⟩ := initial
  obtain ⟨_, _, name, _⟩ := given.2.2.2.2.2 v hv cov
  have owed := (InPlaceCalls.continuation_given h.accepts h.reads at_.into five).2
  exact matchHost R w permits src env start received h free r.m earlier (soFar_before so prefix_)
    (so.before _ prefix_) r run rfl fn args waits dest writes next ctl hc.e hc.hs hc.last
    (hc.passed fn args waits next ctl) st inputs before info a1 out at_.state
    ⟨_, at_.traced, .inl rfl⟩ (EntryRows.owed_listed owed) at_.taken
    (by rw [ctl]; exact given.2.2.2.2.1) v hv cov params ret name owned written

/-- At the executed target, keep the entire operand list, including
the old value for an update. A range of length zero still has a base. -/
theorem ranges_at_target {R : Reader} {src : SourceProgram} {target : CallTarget}
    {sig : EntrySig (R.setting src)} {ty : (R.setting src).Ty} {written : List (R.setting src).Ty}
    {d : DeclaredFn (R.setting src)} (agree : DeclarationAgrees R src target sig ty written d)
    {st : State (R.setting src)} {info : CallInfo (R.setting src)} {a : ArrivalAt (R.setting src)}
    {out : SValuation → Prop} {args : List Owned} {writes : List Place}
    {params : List (RootEntry (R.setting src).toRelSetting)}
    (ctx : info.ctx = d.ctx) (good : info.argumentsFormed st = true)
    (initial : HostArgumentsAt st info a out args writes params)
    {checked : List Held} (physical : CheckedOperands target args checked)
    (members : HostReferencesIn params checked)
    (distinct : DifferentHostReferences checked → HostReferencesAt params checked) :
    HostReferencesAt params checked ∧
      ∀ e ∈ params, e.held.base.isSome = (sig.ranges.lookup e.name).isSome := by
  obtain ⟨hs, bindings, pass, owned, matches_⟩ := physical
  obtain ⟨_, _, _, ret⟩ := initial.1
  have listed := parameter_modes agree.formed (by rw [ctx]; exact agree.types) good ret
  have flags := congrArg (List.map fun p : String × (R.setting src).Ty × Bool => p.2.2) listed
  have modes : (params.map (·.held)).map (·.targets.isSome) = hs.map (·.targets.isSome) := by
    rw [List.map_map] at flags ⊢
    exact (flags.trans agree.modes).trans (passed_modes pass).2.symm
  have values : ownedInputs (params.map (·.held)) = ownedInputs hs := by
    unfold ownedInputs
    rw [List.filterMap_map]
    exact initial.2.1.trans owned.symm
  have order := host_reference_order modes matches_ members distinct
  refine ⟨order, ?_⟩
  have same := same_host_inputs modes values order matches_
  exact passed_ranges (bindings := bindings) agree (ret.1.trans (by rw [ctx])) (by rw [same]; exact pass)

private theorem uniform_arguments {σ : StateSetting} {st : State σ} {info : CallInfo σ}
    {a : ArrivalAt σ} {out : SValuation → Prop} {args : List Owned} {writes : List Place}
    {sig : EntrySig σ} {params : List (RootEntry σ.toRelSetting)} {hs : List Held}
    (formed : sig.formed = true) (types : info.ctx.params = sig.params.map fun p => (p.1, p.2.1))
    (good : info.argumentsFormed st = true)
    (first : HostArgumentsAt st info a out args writes params)
    (order : ∀ ps, HostArgumentsAt st info a out args writes ps → HostReferencesAt ps hs)
    {others : List (RootEntry σ.toRelSetting)} {u : SValuation}
    (second : HostArgumentsAt st info a out args writes others)
    (ret : ReturnArgs σ st info u others) : ReturnArgs σ st info u params := by
  obtain ⟨_, _, _, initial⟩ := first.1
  apply InPlaceCalls.args_alike ret initial.1
  refine same_host_inputs ?_ ?_ (order params first) (order others second)
  · have equal := (parameter_modes formed types good initial).trans (parameter_modes formed types good ret).symm
    have flags := congrArg (List.map fun p : String × σ.Ty × Bool => p.2.2) equal
    rw [List.map_map, List.map_map] at flags ⊢
    exact flags
  · unfold ownedInputs
    rw [List.filterMap_map, List.filterMap_map]
    exact first.2.1.trans second.2.1.symm

/-- Compare at the caller's node, using the declaration of the executed
host. The operand interpretation sees the original store. The resulting
judgment is for the argument arrival, after all moves. -/
theorem host_row_compared {R : Reader} {w : Witness R} {permits : HostPermits}
    {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (so : DescribedSoFar (R := R) src env start received m prior)
    {s : StrandId} {act : ActId} {made : Machine SourcePt} {earlier : List (Machine SourcePt)}
    {g : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
    {host : HostFn} {args : List Owned} {waits : Bool} {dest : Place} {writes : List Place} {next : SourcePt}
    (row : CallRow R src prior s act made earlier g strand store events (.host host args waits dest writes next))
    {q : SPt} {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)} {inputs out : SValuation → Prop} {a1 : ArrivalAt (R.setting src)}
    (at_ : ArgumentsAt R src made earlier s g q before info after st inputs a1 out)
    (five : (SPt.of g.point).phase ≠ 5)
    {t : CallTarget} {names : List String} {sig : EntrySig (R.setting src)}
    {ty : (R.setting src).Ty} {written : List (R.setting src).Ty} {d : DeclaredFn (R.setting src)}
    (agree : DeclarationAgrees R src t sig ty written d) (kind : t.kind = .host host names false)
    (callee : info.callee = t.name) (contract : info.contract = d.contract) (ctx : info.ctx = d.ctx)
    (clauses : ParameterClausesAgree sig d)
    {params : List (RootEntry (R.setting src).toRelSetting)} {v : SValuation} (hv : out v)
    (ret : ReturnArgs (R.setting src) (st.applyAll before) info v params)
    (initial : HostArgumentsAt (st.applyAll before) info a1 out args writes params)
    (arguments : ArgumentsGiven R src made s g st before info (R.reading src made earlier s g) inputs store events
      (.host host args waits dest writes next) a1 out)
    (indexed : ∀ r : RowDone (Started SiteCode) SourcePt R.BodyTy,
      r.R = (w.realized src env start received).run → r.m = made → r.strand = s → r.f = g →
      r.st = strand → r.store = store → r.events = events → r.ctl = .host host args waits dest writes next →
      ∀ hc : HostPlaces.HostCall r dest writes, HostReferenceParameters w src hc.f hc.cb sig ∧
        CheckedOperands t args hc.hs ∧
        ∀ ps, HostArgumentsAt (st.applyAll before) info a1 out args writes ps →
          HostReferencesIn ps hc.hs ∧ (DifferentHostReferences hc.hs → HostReferencesAt ps hc.hs))
    (read : letI := R.bodyTypes src
      ∀ caller calleeRow fn i f b site, AtNode (R.functions src) (w.realization src) g.point fn i f b →
      (b.node i).callSite? = some site → HostSelections caller calleeRow w src made g store fn i site sig params →
      site.callee = t.name → ∀ actual, boundaryOf (R.functions src) t.name = some actual →
      actual.waits = waits → Captures sig made.store params →
      ∃ (tyOf : R.BodyTy → (R.setting src).Ty) (o : OverlapAt R.BodyTy), LawfulCells o.tc ∧ SuppliedRegions sig tyOf actual o ∧
        Interpreted (w.realization src) made g fn i site actual sig tyOf o params) :
    ∃ targets, HostPassed (R.setting src) sig args writes params targets ∧
      HostWriteSites w src made g store events (.host host args waits dest writes next) sig params ∧
      Captures sig a1.store params ∧ comparedApart (R.setting src) info.sig a1.store params [] = true ∧
      ∀ u, out u → CoversUnder (R.setting src) (st.applyAll before) a1 u →
        ReturnArgs (R.setting src) (st.applyAll before) info u params := by
  letI := R.bodyTypes src
  have current := h.runsAt free (newest_reached (soFar_before so row.before).execution)
  obtain ⟨reach, agreed⟩ := current.owned
  obtain ⟨live, other, found, _, pending, mode, callers, stack⟩ := id row.ready
  have eq : other = strand := Option.some.inj (found.symm.trans row.running)
  subst other
  have running : (w.realized src env start received).run.Running made s strand g :=
    ⟨⟨reach.2.2.1, rfl, Realized.run_calm⟩, live, row.running, pending, mode, callers, stack⟩
  have result : (w.realized src env start received).run.result made strand g =
      .ok store events (.host host args waits dest writes next) := row.row
  obtain ⟨_, _, _, _, _, _, atRow⟩ := SharesKept.at_of reach running result
  let r : RowDone (Started SiteCode) SourcePt R.BodyTy :=
    SharesKept.contextOf reach agreed running stack result atRow
  obtain ⟨hc⟩ := HostPlaces.host_call r (name := host) (args := args) (waits := waits)
    (dest := dest) (writes := writes) (n := next) rfl
  obtain ⟨declared, physical, evidence⟩ := indexed r rfl rfl rfl rfl rfl rfl rfl rfl hc
  have good := EntryRows.owed_formed h.accepts
    (InPlaceCalls.continuation_given h.accepts h.reads at_.into five).2 at_.state
  have checked := fun ps (atArgs : HostArgumentsAt (st.applyAll before) info a1 out args writes ps) =>
    ranges_at_target agree ctx good atArgs physical (evidence ps atArgs).1 (evidence ps atArgs).2
  obtain ⟨ordered, ranges⟩ := checked params initial
  have order : ∀ last hs, r.node.evs.getLast? = some last →
      hostPassed r.context (r.R.val r.m r.f) r.store r.f.act last args = some hs →
      HostReferencesAt params hs := by
    intro last hs lastAt given
    obtain rfl := Option.some.inj (lastAt.symm.trans hc.last)
    have same := Option.some.inj (given.symm.trans (hc.passed host args waits next rfl))
    rw [same]
    exact ordered
  obtain ⟨targets, passed⟩ := host_passed agree agree.formed callee ctx good ret ranges initial.2.1 initial.2.2
  have same := arguments.2.2.2.2.1
  have captured := host_captures_at_row r current.toLandsAt rfl hc (fn := host) (waits := waits)
    (next := next) rfl same passed ret order declared
  have returned : ∀ u, out u → CoversUnder (R.setting src) (st.applyAll before) a1 u →
      ReturnArgs (R.setting src) (st.applyAll before) info u params := by
    intro u hu cover
    obtain ⟨ps, otherRet, _, owned, places, _⟩ := arguments.2.2.2.2.2 u hu cover
    exact uniform_arguments agree.formed (by rw [ctx]; exact agree.types) good initial
      (fun ps atArgs => (checked ps atArgs).1)
      ⟨⟨u, hu, cover, otherRet⟩, owned, places⟩ otherRet
  obtain ⟨fn, i, f, b, site, node, call, paths⟩ := host_node h r rfl hc (host := host) (args := args)
    (waits := waits) (next := next) rfl declared order
  obtain ⟨_, _, _, _, dc, own, byCall⟩ := InPlaceCalls.continuation_scoped h.reads at_.into five
  have given : CallEdges.Given (R.stateParams src) before info := ⟨_, _, _, _, dc, byCall⟩
  have formed := (call_transfer h.accepts h.reads at_.into at_.state).2.1
  obtain ⟨caps, moves⟩ := captures_before given.evaluated.1 formed at_.taken hv
    (whole_operands own byCall) (signature_params (info := info) agree ctx) ret captured
  obtain ⟨name, actual, lookup, mode, judged⟩ := host_paths h free so row node call
  have selected := (agree.host host names false kind).1
  rw [selected] at name lookup
  obtain ⟨_, _, lawful, regions, operands⟩ :=
    read _ _ fn i f b site node call paths name actual lookup mode caps
  have whole : ∀ entry ∈ (R.setting src).rowWrites sig.fn, entry.2 = { path := [] } := by
    rw [agree.name]
    exact (agree.host host names false kind).2.2.2.1
  have writtenAt := paths.written (idx := r.fn) (j := r.j) (body := r.b) r.point r.body rfl
    passed agree.formed (List.nodup_cons.mp ret.2.1).2 whole
    (actual := actual) (by rw [name]; exact lookup) regions.views.params regions.views.regions
  have sites : HostWriteSites w src made g store events (.host host args waits dest writes next) sig params :=
    ⟨r, dest, writes, hc, rfl, rfl, rfl, rfl, rfl, r.point, r.body, hc.body, declared,
      ordered, fn, i, f, b, site, node, call,
      name.trans agree.name.symm, paths, writtenAt⟩
  refine ⟨targets, passed, sites, captured, ?_, returned⟩
  exact compared_signature agree kind callee contract ctx clauses
    (compared_at_arguments (a1 := a1) h.laws lawful agree.formed regions caps operands judged moves)

end Kernel.DescribeProof.HostCalls
