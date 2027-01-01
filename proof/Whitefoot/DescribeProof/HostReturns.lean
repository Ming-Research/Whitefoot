module

public import Whitefoot.DescribeProof.HostFinish
public import Whitefoot.DescribeProof.HeaderParts
public import Whitefoot.DescribeProof.StartsPrecede
public import Whitefoot.OwnProofs.CountRows

/-!
# Returning host calls (#2385)

The callee edge, the row that called and the production identify one call. The
theorem below puts together its parameter writes, its result and the way
on from it. It takes no conclusion about calls that ran a body or were joined.

Three facts about the machine that makes the call are not proved here and are
conditions of the theorem:

- `HostReferencesFormed`: the reference the caller's state gives each parameter
  is the one chapter 7's path at the same index forms in the store of the row.
- `HostTargetsReached`: a written target that starts at a parameter of the
  caller is selected by a path of the call site that starts there too.
- `HostNamesStart`: the names the arguments start with hold what was saved.

The first gives the order of the operands (`HostReferencesFormed.ordered`),
and the second the root of each written argument.
-/

@[expose] public section


namespace Kernel.DescribeProof.HostCalls

open CallProof PrefixInduction StateProof StateProof.CallWrites
open FormsProof (PartsFollow)
open _root_.Kernel.DescribeProof.EntryArguments ReferentVersions
open _root_.Kernel.DescribeProof.Formed (walkLeaves)

/-- The reference the caller's state gives each parameter is the one that the
path of the last event's argument at the same index forms in the store of the
row: the same selection, taken with the same key sets. An update's old value
counts towards the index. `HostReferencesMatch` gives membership among the
operands alone, which two swapped read-only references of one type satisfy.
The paths of the site do not give the index either: after a join an argument
can have several, and no premise relates the symbolic valuation that picks one
to chapter 7's. -/
def HostReferencesFormed {R : Reader} (w : Witness R) (src : SourceProgram) (env : Env) (start : EntryStart)
    (received : start.Formed) (prior : List (Machine SourcePt)) : Prop :=
  ∀ r : RowDone (Started SiteCode) SourcePt R.BodyTy, r.R = (w.realized src env start received).run →
    ∀ act earlier fn args waits dest writes next,
      CallRow R src prior r.strand act r.m earlier r.f r.st r.store r.events (.host fn args waits dest writes next) →
    r.ctl = .host fn args waits dest writes next → ∀ e, r.node.evs.getLast? = some e →
    ∀ q before info after st inputs a1 out,
      ArgumentsAt R src r.m earlier r.strand r.f q before info after st inputs a1 out →
      ArgumentsGiven R src r.m r.strand r.f st before info (R.reading src r.m earlier r.strand r.f) inputs r.store
        r.events (.host fn args waits dest writes next) a1 out →
      ∀ params, HostArgumentsAt (st.applyAll before) info a1 out args writes params →
      ∀ (k : Nat) u, (params.map (·.held))[k]? = some u → u.targets.isSome = true →
        ∃ i p, k = i + callOffset e ∧ (CallAccess.callActuals e)[i]? = some (.ref p) ∧
          u.sel? = resolveFormation r.context (r.R.val r.m r.f) r.store r.f.act [] p ∧
          u.selectors = pathSelectors r.store r.f.act (fun _ => none) p

/-- A reference is its selection and the key sets it was taken with. -/
theorem held_of_selection {u v : Held} (ref : u.targets.isSome = true) (sel : u.sel? = v.sel?)
    (keys : u.selectors = v.selectors) : u = v := by
  cases u with
  | owned => cases ref
  | ref q ks =>
    cases v with
    | owned | range => cases sel
    | ref q' ks' =>
      have place : q = q' := Sel.one.inj (Option.some.inj sel)
      have same : ks = ks' := keys
      rw [place, same]
  | range b es ks =>
    cases v with
    | owned | ref => cases sel
    | range b' es' ks' =>
      obtain ⟨base, elements⟩ := Sel.elems.inj (Option.some.inj sel)
      have same : ks = ks' := keys
      rw [base, elements, same]

/-- The operand chapter 7 checks at an index is the one that its path there
forms (`SelectedArgument`), so the references formed from the same paths are
the operands, index by index. -/
theorem formed_references {C P T : Type} [Code C P] [DecidableEq T] {σ : RelSetting}
    {params : List (RootEntry σ)} (d : RowDone C P T) {dest : Place} {writes : List Place}
    (call : HostPlaces.HostCall d dest writes)
    (formed : ∀ (k : Nat) u, (params.map (·.held))[k]? = some u → u.targets.isSome = true →
      ∃ i p, k = i + callOffset call.e ∧ (CallAccess.callActuals call.e)[i]? = some (.ref p) ∧
        u.sel? = resolveFormation d.context (d.R.val d.m d.f) d.store d.f.act [] p ∧
        u.selectors = pathSelectors d.store d.f.act (fun _ => none) p) : HostReferencesAt params call.hs := by
  intro k u at_ ref
  obtain ⟨i, p, rfl, actual, sel, keys⟩ := formed k u at_ ref
  have typed := call.check.typed
  simp only [argsTyped, Bool.and_eq_true, beq_iff_eq] at typed
  have bound := (List.getElem?_eq_some_iff.mp actual).1
  have within : i + callOffset call.e < call.cb.params.length := by
    have count := typed.1
    omega
  obtain ⟨slot, param⟩ : ∃ slot, call.cb.params[i + callOffset call.e]? = some slot :=
    ⟨_, List.getElem?_eq_getElem within⟩
  obtain ⟨v, held⟩ : ∃ v, call.hs[i + callOffset call.e]? = some v :=
    ⟨_, List.getElem?_eq_getElem (by rw [call.length]; exact within)⟩
  have value : (((call.hs.map fun h => (("" : String), h)).take call.cb.params.length).map
      Prod.snd)[i + callOffset call.e]? = some v := by
    rw [List.take_of_length_le (by rw [List.length_map, call.length]; exact Nat.le_refl _), List.map_map]
    exact (congrArg (·[i + callOffset call.e]?) (List.map_id call.hs)).trans held
  have checked := argsMatch_at call.check.rest (i := i) (t := slot.2.1) (v := v)
    (by rw [List.getElem?_drop, Nat.add_comm (callOffset call.e) i, List.getElem?_map, param, Option.map_some]) actual
    (by rw [List.getElem?_drop, Nat.add_comm (callOffset call.e) i, value])
  have selected : SelectedArgument d.context (d.R.val d.m d.f) d.store d.f.act
      (stateBeforeLast d.context d.input d.node.evs) p v := checked.1
  rw [held, held_of_selection ref (sel.trans selected.formed) (keys.trans selected.keys.symm)]

/-- The order of the operands, from the references the paths form. -/
theorem HostReferencesFormed.ordered {R : Reader} {w : Witness R} {src : SourceProgram} {env : Env}
    {start : EntryStart} {received : start.Formed} {prior : List (Machine SourcePt)}
    (formed : HostReferencesFormed w src env start received prior)
    (r : RowDone (Started SiteCode) SourcePt R.BodyTy) (run : r.R = (w.realized src env start received).run)
    {act : ActId} {earlier : List (Machine SourcePt)} {fn : HostFn} {args : List Owned} {waits : Bool}
    {dest : Place} {writes : List Place} {next : SourcePt}
    (row : CallRow R src prior r.strand act r.m earlier r.f r.st r.store r.events
      (.host fn args waits dest writes next))
    (ctl : r.ctl = .host fn args waits dest writes next) (hc : HostPlaces.HostCall r dest writes)
    {q : SPt} {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)} {inputs out : SValuation → Prop} {a1 : ArrivalAt (R.setting src)}
    (at_ : ArgumentsAt R src r.m earlier r.strand r.f q before info after st inputs a1 out)
    (given : ArgumentsGiven R src r.m r.strand r.f st before info (R.reading src r.m earlier r.strand r.f) inputs
      r.store r.events (.host fn args waits dest writes next) a1 out)
    {params : List (RootEntry (R.setting src).toRelSetting)}
    (arguments : HostArgumentsAt (st.applyAll before) info a1 out args writes params) :
    HostReferencesAt params hc.hs :=
  formed_references r hc
    (formed r run _ _ _ _ _ _ _ _ row ctl hc.e hc.last _ _ _ _ _ _ _ _ at_ given params arguments)

/-- Of each argument the host writes through that is not plain, and that
selected some place: the names the argument acts start with hold what was
saved at the reading. -/
def HostNamesStart (R : Reader) (src : SourceProgram) (prior : List (Machine SourcePt)) : Prop :=
  ∀ s act made earlier g strand store events fn args waits dest writes next,
    CallRow R src prior s act made earlier g strand store events (.host fn args waits dest writes next) →
    ∀ q before info after st inputs a1 out, ArgumentsAt R src made earlier s g q before info after st inputs a1 out →
    ∀ params, HostArgumentsAt (st.applyAll before) info a1 out args writes params →
    ∀ v, out v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
    ∀ e ∈ params, ∀ region, (e.name, region) ∈ (R.setting src).rowWrites info.callee →
    ∀ x, info.actualWrite (st.applyAll before).canon (e.name, region) = some x →
    ∀ t, chosenTargets (st.applyAll before) v x = [t] → ¬ PlainReference (st.applyAll before) x.1 t e.held →
      heldPlaces e.held ≠ [] → HostNameStart st before (R.reading src made earlier s g) inputs

/-- `HostTargetReached` of each host call: chapter 7's site and the symbolic
target agree on the parameter of the caller that a write goes through. -/
def HostTargetsReached {R : Reader} (w : Witness R) (src : SourceProgram) (prior : List (Machine SourcePt)) : Prop :=
  ∀ s act made earlier g strand store events fn args waits dest writes next,
    CallRow R src prior s act made earlier g strand store events (.host fn args waits dest writes next) →
    ∀ q before info after st inputs a1 out, ArgumentsAt R src made earlier s g q before info after st inputs a1 out →
    ArgumentsGiven R src made s g st before info (R.reading src made earlier s g) inputs store events
      (.host fn args waits dest writes next) a1 out →
    ∀ params, HostArgumentsAt (st.applyAll before) info a1 out args writes params →
      HostTargetReached w src made g store (st.applyAll before) info a1 out params

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}

/-- The body of the host function the last event names is that of the
target the row was made for. `CalleesNamed` gives it from the continuation. -/
theorem host_body_named (h : DescribePremises w permits src env start received)
    (r : RowDone (Started SiteCode) SourcePt R.BodyTy) (run : r.R = (w.realized src env start received).run)
    {dest : Place} {writes : List Place} (hc : HostPlaces.HostCall r dest writes)
    {q : SPt} {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation (SPt.of r.f.point) before info after) :
    info.callee = w.views.name hc.f ∧ (R.bodies src)[hc.f]? = some hc.cb := by
  have point := r.point
  have body := r.body
  have callee := hc.body
  rw [run] at point body callee
  exact ⟨h.callees.calls r.f.point r.fn r.j r.b r.node hc.e hc.f hc.ws point body r.atNode hc.last hc.callee
    q before info after into, callee⟩

/-- Recover the indexed operands and their interpretation before considering either replay or result delivery. -/
private theorem host_inputs_at (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)}
    {s : StrandId} {f g : Frame SourcePt} {strand : Strand SourcePt} {store : Store}
    {events : List RowEvent} {fn : HostFn} {args : List Owned} {waits : Bool}
    {dest : Place} {writes : List Place} {next : SourcePt}
    {q : SPt} {pre post : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)} {inputs out : SValuation → Prop} {a1 : ArrivalAt (R.setting src)}
    (row : CallRow R src prior s f.readAct made earlier g strand store events (.host fn args waits dest writes next))
    (at_ : ArgumentsAt R src made earlier s g q pre info post st inputs a1 out)
    (orderedAt : ∀ r : RowDone (Started SiteCode) SourcePt R.BodyTy,
      r.R = (w.realized src env start received).run → r.m = made → r.strand = s → r.f = g →
      r.st = strand → r.store = store → r.events = events → r.ctl = .host fn args waits dest writes next →
      ∀ hc : HostPlaces.HostCall r dest writes,
        ∀ ps, HostArgumentsAt (st.applyAll pre) info a1 out args writes ps → HostReferencesAt ps hc.hs)
    (five : (SPt.of g.point).phase ≠ 5)
    {offset : Nat} {target : CallTarget} {listed : List String}
    {sig : EntrySig (R.setting src)} {ty : (R.setting src).Ty} {written : List (R.setting src).Ty}
    {d : DeclaredFn (R.setting src)}
    (found : (R.params src).target g.point.fn offset = some target)
    (kind : target.kind = .host fn listed false)
    (callee : info.callee = target.name)
    (declared : R.declaration src target.name = some (sig, ty, written))
    (symbolic : (R.stateParams src).declared target.name = some d)
    (agree : DeclarationAgrees R src target sig ty written d) (ctx : info.ctx = d.ctx) :
    ParameterClausesAgree sig d ∧
    (∀ r : RowDone (Started SiteCode) SourcePt R.BodyTy,
      r.R = (w.realized src env start received).run → r.m = made → r.strand = s → r.f = g →
      r.st = strand → r.store = store → r.events = events → r.ctl = .host fn args waits dest writes next →
      ∀ hc : HostPlaces.HostCall r dest writes, HostReferenceParameters w src hc.f hc.cb sig ∧
        ∀ ps, HostArgumentsAt (st.applyAll pre) info a1 out args writes ps → HostReferencesAt ps hc.hs) ∧
    (∀ params, HostArgumentsAt (st.applyAll pre) info a1 out args writes params →
      letI := R.bodyTypes src
      ∀ callerRow calleeRow fn i f b site, AtNode (R.functions src) (w.realization src) g.point fn i f b →
      (b.node i).callSite? = some site → HostSelections callerRow calleeRow w src made g store fn i site sig params →
      site.callee = target.name → ∀ actual, boundaryOf (R.functions src) target.name = some actual →
      actual.waits = waits → Captures sig made.store params →
      ∃ (tyOf : R.BodyTy → (R.setting src).Ty) (o : OverlapAt R.BodyTy), LawfulCells o.tc ∧ SuppliedRegions sig tyOf actual o ∧
        Interpreted (w.realization src) made g fn i site actual sig tyOf o params) := by
  have name := (agree.host fn listed false kind).1
  obtain ⟨clauses, parameters⟩ :=
    h.hostRead.declared g.point.fn offset target found fn listed kind sig ty written declared d symbolic
  have before := soFar_before so row.before
  have current := newest_reached before.execution
  refine ⟨clauses, ?_, ?_⟩
  · intro r run rm rs rf rst rstore rev ctl hc
    have order := orderedAt r run rm rs rf rst rstore rev ctl hc
    subst rm rs rf rst rstore rev
    obtain ⟨calleeName, body⟩ := host_body_named h r run hc at_.into
    exact ⟨parameters hc.f hc.cb (calleeName.symm.trans callee) body, order⟩
  · intro params args_ callerRow calleeRow fn' i f' b site node call selections named actual lookup _ captures
    obtain ⟨alive, st', at', _, pending, mode, rest⟩ := row.ready
    obtain rfl := Option.some.inj (row.running.symm.trans at')
    rw [← name] at declared lookup named
    obtain ⟨⟨_, _, _, ret⟩, owned, _⟩ := args_
    have good := EntryRows.owed_formed h.accepts
      (InPlaceCalls.continuation_given h.accepts h.reads at_.into five).2 at_.state
    have order := parameter_modes agree.formed (by rw [ctx]; exact agree.types) good ret
    obtain ⟨tyOf, o, cells, regions, operands⟩ := h.hostRead.interpreted free made s strand g before.inOrder
      ⟨current, alive, row.running, pending, mode, rest⟩ store events fn args waits dest writes next row.row
      sig ty written declared fn' i f' b site node call named actual lookup params order owned selections.operands captures
    refine ⟨tyOf, o, ?_, regions, operands⟩
    rw [cells]
    exact CountRows.cells_lawful ((h.runsAt free current).owned).1

/-- A candidate host return uses the actual row for the declaration
and the specified argument evaluation for the callee and its captures.
The delivered edge need not coincide with the specified continuation. -/
theorem host_replay_apart (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)}
    {s : StrandId} {f g : Frame SourcePt} {strand : Strand SourcePt} {store : Store}
    {events : List RowEvent} {fn : HostFn} {args : List Owned} {waits : Bool}
    {dest : Place} {writes : List Place} {next : SourcePt}
    {q : SPt} {pre post : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)} {inputs out : SValuation → Prop} {a1 : ArrivalAt (R.setting src)}
    (row : CallRow R src prior s f.readAct made earlier g strand store events (.host fn args waits dest writes next))
    (at_ : ArgumentsAt R src made earlier s g q pre info post st inputs a1 out)
    (given : ArgumentsGiven R src made s g st pre info (R.reading src made earlier s g) inputs store events
      (.host fn args waits dest writes next) a1 out)
    (orderedAt : ∀ r : RowDone (Started SiteCode) SourcePt R.BodyTy,
      r.R = (w.realized src env start received).run → r.m = made → r.strand = s → r.f = g →
      r.st = strand → r.store = store → r.events = events → r.ctl = .host fn args waits dest writes next →
      ∀ hc : HostPlaces.HostCall r dest writes,
        ∀ ps, HostArgumentsAt (st.applyAll pre) info a1 out args writes ps → HostReferencesAt ps hc.hs)
    (sources : (R.setting src).rowWrites info.callee ≠ [] →
      ∀ params, HostArgumentsAt (st.applyAll pre) info a1 out args writes params →
        HostWriteInputs w src made earlier s g st pre inputs info a1 out params ∧
        HostTargetReached w src made g store (st.applyAll pre) info a1 out params)
    (covered : RunsCovered) (frames : FramesAgree) (reach : ParametersReachStorage)
    (led : EveryDescribed CallLed) (selects : EveryDescribed SelectsReferences)
    {atEnd : Machine SourcePt}
    {v : SValuation} (hv : out v) (cov : CoversUnder (R.setting src) (st.applyAll pre) a1 v)
    {a2 : ArrivalAt (R.setting src)} {ending : List (RootEntry (R.setting src).toRelSetting)} :
    let state := st.applyAll pre
    let ws := callPlaces (R.setting src) state info v a1.store
    TakenAfter R src (m :: prior) s made earlier g store events (.host fn args waits dest writes next)
      ws a1 a2 ending atEnd →
    (ws ≠ [] → Returns.LookupCrossings state a1 a2 ws) →
    (ws ≠ [] → Returns.WrittenObservations state a1 a2 ws) →
    (∀ x ∈ ws, PlaceApart state a2 x.1 x.2 true) ∧ lookupsKept state a1 a2 ws = true := by
  have runs := h.runsAt free (newest_reached (soFar_before so row.before).execution)
  have plain := Others.ready_plain runs row.ready
  obtain ⟨z, _, _, _, _, here⟩ := FormsProof.here_of runs covered (so.before _ row.before) row.ready
    (SiteCode.has_of_ran h.contexts.sites plain row.row)
  have eq : z = strand := Option.some.inj (here.at_.symm.trans row.running)
  subst z
  obtain ⟨_, _, _, _, _, _, landed, _⟩ :=
    CallLanding.delivery_edge (ctl := .host fn args waits dest writes next) .host h.accepts h.reads here
      row.row ⟨q, pre, info, post, at_.into⟩
  obtain ⟨five, offset, target, listed, sig, ty, written, d, found, kind, _, name, _, declared, symbolic, agree⟩ :=
    host_target h row landed here
  obtain ⟨_, _, actual, _⟩ := given.2.2.2.2.2 v hv cov
  have callee : info.callee = target.name := actual.symm.trans name
  obtain ⟨_, lookup, contract, ctx, _⟩ :=
    (InPlaceCalls.continuation_given h.accepts h.reads at_.into five).1.contract
  rw [callee] at lookup
  obtain rfl := Option.some.inj (lookup.symm.trans symbolic)
  obtain ⟨clauses, indexed, read⟩ := host_inputs_at h free so row at_ orderedAt five found kind
    callee declared symbolic agree ctx
  obtain ⟨params, targets, passed, captures, selected, returned, _, resolve⟩ :=
    host_write_arguments h covered free so row at_ given five frames reach kind agree callee contract ctx
      clauses indexed read (fun nonempty ps hp _ _ => sources nonempty ps hp)
  have whole : ∀ w ∈ (R.setting src).rowWrites info.callee, w.2 = { path := [] } := by
    rw [callee]
    exact (agree.host fn listed false kind).2.2.2.1
  rw [← name] at declared
  exact host_apart_after h covered free frames reach led selects so row at_ five given passed captures
    returned declared (callee.trans agree.name.symm) whole selected resolve hv cov

/-- A call of the host is what `HostCallDescribed` says at each machine of an
execution, given the three conditions for the execution. The
version of a parameter's referent comes from the caller's own run. -/
theorem host_call_described (h : DescribePremises w permits src env start received)
    (covered : RunsCovered) (accepted : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (known : CodeKnown R src) (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q)
    (writesBack : HostCallWritesBack R src env start m prior)
    (apart : CallWriteApart R src env start m prior) (reads : ReadsThere R src m prior)
    (frames : FramesAgree) (reach : ParametersReachStorage) (led : EveryDescribed CallLed)
    (selects : EveryDescribed SelectsReferences)
    (versions : ∀ s act made earlier g strand store events fn args waits dest writes next,
      CallRow R src prior s act made earlier g strand store events (.host fn args waits dest writes next) →
        HostVersionInputs w src made earlier s g)
    (references : HostReferencesFormed w src env start received prior)
    (names : HostNamesStart R src prior) (reached : HostTargetsReached w src prior) :
    HostCallDescribed R src env start m prior := by
  intro s f ready arrives made earlier g strand store events fn args waits dest writes next row passes
  obtain ⟨closed, caller, t, e, live, source, dst, c, called, landed, into, atCall⟩ :=
    delivery_at h covered free so row .host passes
  refine ⟨e.callPoint, e.acts, c.info, (walkLeaves e c.after).2, into, ?_⟩
  intro st inputs a1 out at_ initial slots given
  have here := atCall st inputs a1 out at_ initial slots
  obtain ⟨five, offset, target, listed, sig, ty, written, d, found, kind, _, name, callee, declared, symbolic, agree,
    contract, ctx, type⟩ := host_declaration h row landed here at_
  have orderedAt : ∀ r : RowDone (Started SiteCode) SourcePt R.BodyTy,
      r.R = (w.realized src env start received).run → r.m = made → r.strand = s → r.f = g →
      r.st = strand → r.store = store → r.events = events → r.ctl = .host fn args waits dest writes next →
      ∀ hc : HostPlaces.HostCall r dest writes,
        ∀ ps, HostArgumentsAt (st.applyAll e.acts) c.info a1 out args writes ps → HostReferencesAt ps hc.hs := by
    intro r run rm rs rf rst rstore rev ctl hc
    subst rm rs rf rst rstore rev
    exact fun _ arguments => references.ordered r run row ctl hc at_ given arguments
  obtain ⟨clauses, indexed, read⟩ := host_inputs_at h free so row at_ orderedAt five found kind
    callee declared symbolic agree ctx
  refine written_delivery h covered free so known accepted writesBack apart reads ready arrives row at_ given dst here
    landed live source called closed parts frames reach led selects kind declared agree callee contract ctx type clauses
    indexed read ?_
  · intro _ params args_ _ _
    refine ⟨fun v hv cov a mem region written_ x actual t' only indirect => ⟨?_, fun _ _ => ?_⟩, ?_⟩
    · exact names _ _ _ _ _ _ _ _ _ _ _ _ _ _ row _ _ _ _ _ _ _ _ at_ params args_ v hv cov a mem region written_ x
        actual t' only indirect
    · exact versions _ _ _ _ _ _ _ _ _ _ _ _ _ _ row
    · exact reached _ _ _ _ _ _ _ _ _ _ _ _ _ _ row _ _ _ _ _ _ _ _ at_ given params args_

/-- The host half of the calls that enter no body, from the statements that
other proofs own and the three conditions above. The versions are those of the
caller where it makes the call. -/
theorem hostCallsDescribed_of (referents : ReferentsTyped)
    (entries : LoopsPassTheirEntry) (headers : LoopHeadersUnderCuts) (calls : CallWritesUnderCuts)
    (ended : EndedStayEnded) (filled : WrittenReferentsThere)
    (given : ∀ (R : Reader) (w : Witness R) (permits : HostPermits) (src : SourceProgram) (env : Env)
      (start : EntryStart) (received : start.Formed), DescribePremises w permits src env start received →
        RaceFreeRuns (R.started src start received) env →
        ∀ (m : Machine SourcePt) (prior : List (Machine SourcePt)),
          DescribedSoFar (R := R) src env start received m prior →
            HostReferencesFormed w src env start received prior ∧ HostNamesStart R src prior ∧
              HostTargetsReached w src prior) :
    HostCallsDescribed := by
  intro _ back led frames reach writes covered formed typed others rows ways references reads R w permits src env start
    received h free m prior so
  obtain ⟨operands, names, reached⟩ := given R w permits src env start received h free m prior so
  exact host_call_described h covered formed free so (codeKnown covered formed startedCallsPrecede h.static)
    (fun p q e eacts acts info est st T => headerPartsFollow formed R src h.accepts h.reads h.laws q e p eacts acts info est st T)
    (back writes covered formed typed others rows ways references reads R w permits src env start received h free m
      prior so)
    (writes covered formed typed others rows ways references reads R w permits src env start received h free m prior so)
    (reads covered formed R w permits src env start received h free m prior so) frames reach led
    (references covered formed ways)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ row => host_version_inputs covered typed ways references referents entries
      headers calls ended filled h free so row)
    operands names reached

end Kernel.DescribeProof.HostCalls
